import { test } from 'node:test';
import assert from 'node:assert/strict';

import { stripComments, stripProof, stripDecreasing, docstringAt, topLevelAssign, maskLiterals, blankComments, sectionScopes } from '../../src/lean/closure.js';

test('stripComments removes line, block, nested and doc comments', () => {
  const src = [
    '/-- doc with /- nested -/ part -/',
    'def f (n : Nat) : Nat := -- trailing',
    '  n /- inline -/ + 1',
    '',
    '/-! module doc -/',
    'def g := 2',
  ].join('\n');
  assert.equal(stripComments(src), 'def f (n : Nat) : Nat :=\n  n   + 1\ndef g := 2');
});

test('a removed block comment leaves a space, so tokens do not merge', () => {
  assert.equal(stripComments('theorem t : Nat.succ/- why -/n = n + 1'), 'theorem t : Nat.succ n = n + 1');
  // line numbers are preserved by blankComments
  assert.equal(blankComments('a /- x\ny -/ b\nc').split('\n').length, 3);
});

test('quoted identifiers are opaque to comment and proof detection', () => {
  assert.equal(stripProof(stripComments('theorem «a--b» : True := trivial')), 'theorem «a--b» : True');
  assert.equal(stripProof(stripComments('theorem «x /- y» (h : «z := w») : True := trivial -- c')), 'theorem «x /- y» (h : «z := w») : True');
  assert.equal(stripProof('theorem t (h : «let») : True := trivial'), 'theorem t (h : «let») : True');
});

test('whitespace cleanup leaves multi-line string literals verbatim', () => {
  assert.equal(stripComments('theorem t : "a  \n\nb".length = 6 := by decide  \n\n  -- c\n'), 'theorem t : "a  \n\nb".length = 6 := by decide');
  assert.equal(stripProof(stripComments('theorem t : "a  \n\nb".length = 6 := by decide')), 'theorem t : "a  \n\nb".length = 6');
  assert.equal(stripComments('\n\n  def f := 1   \n\n\n  def g := 2 -- c\n'), '  def f := 1\n  def g := 2');
});

test('maskLiterals hides literal contents but keeps length and line breaks', () => {
  const src = 'def s := "a\n(b" ++ \'(\' ++ r#"x"y"# -- c (';
  const m = maskLiterals(src);
  assert.equal(m.length, src.length);
  assert.equal(m.split('\n').length, 2);
  assert.ok(!m.includes('('));
  assert.ok(m.startsWith('def s := "'));
});

test('stripComments keeps string and char literals', () => {
  assert.equal(stripComments('def s := "a -- b /- c -/" -- gone'), 'def s := "a -- b /- c -/"');
  assert.equal(stripComments('def s := "esc \\" -- still string" ++ x'), 'def s := "esc \\" -- still string" ++ x');
  assert.equal(stripComments("def c := '\"' -- gone"), "def c := '\"'");
  assert.equal(stripComments("def c := '-' -- gone"), "def c := '-'");
  // a prime after an identifier is not a char literal
  assert.equal(stripComments("theorem x' (h' : a) : b' := h' -- gone"), "theorem x' (h' : a) : b' := h'");
});

test('stripProof cuts at the first top-level := and at equation-style bodies', () => {
  assert.equal(stripProof('theorem t (n : Nat) : n = n := by\n  rfl'), 'theorem t (n : Nat) : n = n');
  assert.equal(stripProof('theorem t (h : (fun x => x) = id := rfl) : True := trivial'), 'theorem t (h : (fun x => x) = id := rfl) : True');
  assert.equal(stripProof('theorem t : ∀ n : Nat, n = n\n  | 0 => rfl\n  | n + 1 => rfl'), 'theorem t : ∀ n : Nat, n = n');
  assert.equal(stripProof('theorem t : "a := b".length = 6 := rfl'), 'theorem t : "a := b".length = 6');
  assert.equal(stripProof('axiom a : True'), 'axiom a : True');
  // char literals do not count as brackets
  assert.equal(stripProof("theorem t : '(' = '(' := rfl"), "theorem t : '(' = '('");
  assert.equal(stripProof("theorem t : '⟨' ≠ ')' := by decide"), "theorem t : '⟨' ≠ ')'");
  // a let/have in the statement owns its :=
  assert.equal(stripProof('theorem t : let x := 1; x = 1 := by rfl'), 'theorem t : let x := 1; x = 1');
  assert.equal(stripProof('theorem t : (have h : True := trivial; True) ∧ let a := 2\n  a = 2 := by simp'),
    'theorem t : (have h : True := trivial; True) ∧ let a := 2\n  a = 2');
  // a match in the statement: its arms are not an equation-style body
  assert.equal(stripProof('theorem t (n : Nat) : match n with\n  | 0 => True\n  | _ + 1 => True := by\n  cases n <;> trivial'),
    'theorem t (n : Nat) : match n with\n  | 0 => True\n  | _ + 1 => True');
  assert.equal(topLevelAssign('no assignment'), -1);
});

test('stripDecreasing drops decreasing_by blocks only', () => {
  const src = 'def f (n : Nat) : Nat :=\n  if n = 0 then 0 else f (n - 1)\ntermination_by n\ndecreasing_by\n  simp_wf\n  omega\ndef g := 1';
  assert.equal(stripDecreasing(src), 'def f (n : Nat) : Nat :=\n  if n = 0 then 0 else f (n - 1)\ntermination_by n\ndef g := 1');
  assert.equal(stripDecreasing('  termination_by n decreasing_by omega\n  where h := 1'), '  termination_by n\n  where h := 1');
  // inside literals it is just text
  assert.equal(stripDecreasing('def label := "decreasing_by"'), 'def label := "decreasing_by"');
  assert.equal(stripDecreasing('def s := "a\ndecreasing_by b"\ndef t := 1'), 'def s := "a\ndecreasing_by b"\ndef t := 1');
  assert.equal(stripDecreasing('def decreasing_by_x := 1'), 'def decreasing_by_x := 1');
});

test('docstringAt reads a leading or preceding docstring', () => {
  const lines = [
    '/-- First',
    '    line two. -/',
    '@[simp] theorem a : True := trivial',
    '',
    '/-- Before the range. -/',
    'theorem b : True := trivial',
    'theorem c : True := trivial',
    '@[simp] /-- not first -/ theorem d : True := trivial',
  ];
  assert.equal(docstringAt(lines, 1, 3), 'First line two.');
  assert.equal(docstringAt(lines, 6, 6), 'Before the range.');
  assert.equal(docstringAt(lines, 7, 7), null);
  assert.equal(docstringAt(['/-- has /- nested -/ text -/', 'theorem e : True := trivial'], 1, 2), 'has /- nested -/ text');
  // a plain comment before an undocumented theorem does not borrow an earlier docstring
  const borrow = ['/-- doc of a -/', 'theorem a : True := trivial', '/- plain comment -/', 'theorem b : True := trivial'];
  assert.equal(docstringAt(borrow, 4, 4), null);
  assert.equal(docstringAt(['/-- outer /- inner -/ end -/', 'theorem f : True := trivial'], 2, 2), 'outer /- inner -/ end');
  assert.equal(docstringAt(['/-! module doc -/', 'theorem g : True := trivial'], 2, 2), null);
});

test('sectionScopes tracks variable/include/omit through namespaces and sections', () => {
  const lines = [
    'namespace A',               // 1
    'variable (x : Nat)',        // 2
    'section S',                 // 3
    'variable (h : x > 0)',      // 4
    '  (k : Nat)',               // 5
    'include h',                 // 6
    'theorem t1 : x ≠ 0 := sorry', // 7
    'omit h in',                 // 8
    'theorem t2 : True := sorry', // 9
    'end S',                     // 10
    'theorem t3 : True := sorry', // 11
    '/- variable (fake : Nat) -/', // 12
    'def s := "',                // 13
    'variable (alsoFake : Nat)"', // 14
    'end A',                     // 15
    'theorem t4 : True := sorry', // 16
  ];
  const at = sectionScopes(lines);
  assert.deepEqual(at(7), ['variable (x : Nat)', 'variable (h : x > 0)\n  (k : Nat)', 'include h']);
  assert.deepEqual(at(9), ['variable (x : Nat)', 'variable (h : x > 0)\n  (k : Nat)', 'include h', 'omit h in']);
  assert.deepEqual(at(11), ['variable (x : Nat)']);
  assert.deepEqual(at(15), ['variable (x : Nat)']);
  assert.deepEqual(at(16), []);
});

test('a line-leading |> pipeline is part of the statement, not an equation body', () => {
  assert.equal(stripProof('theorem pipe : 1\n  |> (fun n => n = 1) := rfl'), 'theorem pipe : 1\n  |> (fun n => n = 1)');
});

test('omit … in applies to the next declaration across blank lines and indentation', () => {
  const lines = [
    'variable (h : True)', // 1
    'include h',           // 2
    'omit h in',           // 3
    '',                    // 4
    '  theorem t : True := trivial', // 5
    'theorem u : True := trivial',   // 6
  ];
  const at = sectionScopes(lines);
  assert.deepEqual(at(5), ['variable (h : True)', 'include h', 'omit h in']);
  assert.deepEqual(at(6), ['variable (h : True)', 'include h']);
});

test('a same-line `omit … in` applies to that declaration only', () => {
  const at = sectionScopes(['variable (h : True)', 'include h', 'omit h in theorem t : True := trivial', 'theorem u : True := h']);
  assert.deepEqual(at(3), ['variable (h : True)', 'include h', 'omit h in']);
  assert.deepEqual(at(4), ['variable (h : True)', 'include h']);
});

test('an indented declaration after a command is not part of the command', () => {
  const at = sectionScopes(['variable (h : True)', 'include h', '  theorem v : True := h', 'theorem w : True := h']);
  assert.deepEqual(at(3), ['variable (h : True)', 'include h']);
  assert.deepEqual(at(4), ['variable (h : True)', 'include h']);
});

test('equations of a `let` inside the statement are not the proof', () => {
  assert.equal(
    stripProof('theorem t : let f : Nat → Nat\n    | 0 => 0\n    | n + 1 => n\n  f 0 = 0 := rfl'),
    'theorem t : let f : Nat → Nat\n    | 0 => 0\n    | n + 1 => n\n  f 0 = 0');
});

test('nested `omit … in` commands all apply to the declaration', () => {
  const at = sectionScopes(['variable (h1 h2 : True)', 'include h1 h2', 'omit h1 in', 'omit h2 in', 'theorem t : True := trivial']);
  assert.deepEqual(at(5), ['variable (h1 h2 : True)', 'include h1 h2', 'omit h1 in', 'omit h2 in']);
});

test('a docstring inside a line comment is not a docstring', () => {
  assert.equal(docstringAt(['-- /-- unrelated -/', 'theorem t : True := trivial'], 2, 2), null);
  assert.equal(docstringAt(['/-- real -/', 'theorem t : True := trivial'], 2, 2), 'real');
});

test('a name that starts with decreasing_by is not a decreasing_by block', () => {
  assert.equal(stripDecreasing('def x := if decreasing_by.foo then true else false'), 'def x := if decreasing_by.foo then true else false');
});

test('another `… in` command between `omit … in` and the theorem keeps the omit', () => {
  const at = sectionScopes(['variable (h : False)', 'include h', 'omit h in', 'open Nat in', 'theorem t : True := trivial']);
  assert.deepEqual(at(5), ['variable (h : False)', 'include h', 'omit h in']);
});

test('letI and haveI in the statement are not the proof', () => {
  assert.equal(stripProof('theorem t : letI : Inhabited Nat := ⟨37⟩; (default : Nat) = 37 := rfl'),
    'theorem t : letI : Inhabited Nat := ⟨37⟩; (default : Nat) = 37');
  assert.equal(stripProof('theorem t : haveI : Inhabited Nat := ⟨37⟩; (default : Nat) = 37 := rfl'),
    'theorem t : haveI : Inhabited Nat := ⟨37⟩; (default : Nat) = 37');
});

test('same-line equations of a let in the statement are not the proof', () => {
  for (const kw of ['let', 'letI', 'haveI']) {
    assert.equal(stripProof(`theorem t : ${kw} f : Nat → Nat | 0 => 0 | n+1 => n; f 0 = 0 := rfl`),
      `theorem t : ${kw} f : Nat → Nat | 0 => 0 | n+1 => n; f 0 = 0`);
  }
});

test('multi-line `… in` commands between `omit … in` and the theorem keep the omit', () => {
  const head = ['variable (h₁ h₂ : True)', 'include h₁ h₂'];
  const nested = sectionScopes([...head, 'omit h₁ in', 'omit h₂', '  in', 'theorem t : True := trivial']);
  assert.deepEqual(nested(6), [...head, 'omit h₁ in', 'omit h₂\n  in']);
  const open = sectionScopes([...head, 'omit h₁ in', 'open Nat', '  Int in', 'theorem t : True := trivial']);
  assert.deepEqual(open(6), [...head, 'omit h₁ in']);
});

test('an identifier ending in "in" does not extend an `omit … in` to the next theorem', () => {
  const at = sectionScopes(['variable (h : True)', 'include h', 'omit h in', 'theorem t : True := αin', 'theorem u : True := h']);
  assert.deepEqual(at(4), ['variable (h : True)', 'include h', 'omit h in']);
  assert.deepEqual(at(5), ['variable (h : True)', 'include h']);
});
