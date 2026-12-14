import { test } from 'node:test';
import assert from 'node:assert/strict';
import { fileURLToPath } from 'node:url';

import { loadProbe, findProbeFile, resolveTheorem, cleanName, fromJson } from '../../src/lean/probe.js';
import { buildContext, matchesStopAt } from '../../src/lean/closure.js';

const ROOT = fileURLToPath(new URL('../fixtures/lean-demo', import.meta.url));
const probe = loadProbe(ROOT);
const ctx = (name, opts) => buildContext(probe, ROOT, resolveTheorem(probe.atoms, name).key, opts);

test('a project directory resolves to .verilib/probes/lean_*.json', () => {
  assert.match(findProbeFile(ROOT), /\.verilib\/probes\/lean_Demo_0\.1\.0\.json$/);
  assert.equal(probe.source.package, 'Demo');
  assert.equal(probe.schemaVersion, '3.0');
});

test('bare atom dicts are accepted; other schemas are rejected', () => {
  assert.equal(Object.keys(fromJson({ 'probe:A': { kind: 'def' } }).atoms).length, 1);
  assert.throws(() => fromJson({ schema: 'probe-lean/viewify', data: {} }), /not probe-lean\/extract/);
});

test('resolveTheorem: exact, unique suffix, ambiguous, missing, private', () => {
  assert.equal(resolveTheorem(probe.atoms, 'Demo.step_ok').key, 'probe:Demo.step_ok');
  assert.equal(resolveTheorem(probe.atoms, 'step_ok').key, 'probe:Demo.step_ok');
  assert.equal(resolveTheorem(probe.atoms, 'probe:Demo.step_ok').key, 'probe:Demo.step_ok');
  assert.match(resolveTheorem(probe.atoms, 'same').error, /matches 2 theorems/);
  assert.equal(resolveTheorem(probe.atoms, 'A.same').key, 'probe:Demo.A.same');
  assert.match(resolveTheorem(probe.atoms, 'nope').error, /no theorem named/);
  assert.match(resolveTheorem(probe.atoms, 'ep_ok').error, /no theorem named/); // whole components only
  assert.match(resolveTheorem(probe.atoms, 'deep1').error, /no theorem named/); // defs are not theorems
  const priv = resolveTheorem(probe.atoms, 'Demo.priv_spec').key;
  assert.equal(priv, 'probe:_private.Demo.Spec.0.Demo.priv_spec');
  assert.equal(cleanName(priv, probe.atoms[priv]), 'Demo.priv_spec');
});

test('closure follows type deps, maps projections to their structure, drops nested ranges', () => {
  const c = ctx('step_ok');
  assert.deepEqual(c.units, ['Demo.Counter', 'Demo.Counter.ok', 'Demo.Counter.step']);
  // the generated Repr instance's one-line range is nested in the structure and is not repeated
  assert.equal(c.code.match(/deriving Repr/g).length, 1);
  assert.equal(c.code, [
    '-- context definitions',
    '-- Demo.Counter',
    'structure Counter where',
    '  val : Nat',
    '  cap : Nat',
    '  deriving Repr',
    '',
    '-- Demo.Counter.ok',
    'def Counter.ok (c : Counter) : Prop := c.val ≤ c.cap',
    '',
    '-- Demo.Counter.step',
    'def Counter.step (c : Counter) : Counter :=',
    '  if c.val < c.cap then { c with val := c.val + 1 } else c',
    '',
    '-- the theorem',
    'theorem step_ok (c : Counter) (h : c.ok) : c.step.ok',
  ].join('\n'));
  assert.equal(c.codePath, 'Demo/Spec.lean');
  assert.equal(c.line, 5);
});

test('dependencies come first; root docstring and proof are stripped', () => {
  const c = ctx('deep_spec');
  assert.deepEqual(c.units, ['Demo.deep3', 'Demo.deep2', 'Demo.deep1']);
  assert.ok(!c.code.includes('simp'));
  assert.ok(!c.code.includes('a block'));
  const u = ctx('uses_helper');
  assert.ok(!u.code.includes('helper value'), 'docstring stripped');
  assert.ok(u.code.endsWith('@[simp] theorem uses_helper (n : Nat) : (viaHelper n).val = n + 3'));
});

test('theorems are never entered', () => {
  const c = ctx('uses_helper');
  assert.deepEqual(c.skippedTheorems, ['Demo.helper_lemma']);
  assert.deepEqual(c.units, ['Demo.deep3', 'Demo.viaHelper']);
  assert.ok(!c.code.includes('-- Demo.helper_lemma'));
});

test('decreasing_by blocks are stripped from context definitions', () => {
  const c = ctx('countdown_zero');
  assert.match(c.code, /termination_by n\n/);
  assert.doesNotMatch(c.code, /decreasing_by|simp_wf|omega/);
});

test('budget drops the deepest definitions first and names them', () => {
  const full = ctx('deep_spec');
  assert.deepEqual(full.truncated, []);
  const c = ctx('deep_spec', { budget: 60 });
  assert.deepEqual(c.truncated, ['Demo.deep3', 'Demo.deep2']);
  assert.deepEqual(c.units, ['Demo.deep1']);
  assert.match(c.code, /-- \(2 further definitions not shown, over the context budget: Demo\.deep3, Demo\.deep2\)/);
  assert.ok(c.code.endsWith('theorem deep_spec (n : Nat) : deep1 n = n + 3'));
  // budget 0 means unlimited
  assert.deepEqual(ctx('deep_spec', { budget: 0 }).truncated, []);
});

test('maxDepth stops the walk and names what it left out', () => {
  const c = ctx('deep_spec', { maxDepth: 1 });
  assert.deepEqual(c.units, ['Demo.deep1']);
  assert.deepEqual(c.beyondMaxDepth, ['Demo.deep2']);
  assert.match(c.code, /-- \(1 further definitions not shown, beyond the maximum depth: Demo\.deep2\)/);
  assert.deepEqual(ctx('deep_spec').beyondMaxDepth, []);
  assert.deepEqual(ctx('deep_spec', { maxDepth: 2 }).units, ['Demo.deep2', 'Demo.deep1']);
});

test('stopAt: reviewed names and namespace prefixes become stubs and are not expanded', () => {
  const c = ctx('deep_spec', { stopAt: ['Demo.deep2'] });
  assert.deepEqual(c.units, ['Demo.deep1']);
  assert.deepEqual(c.stubs, ['Demo.deep2']);
  assert.match(c.code, /^-- context definitions\n-- reviewed: Demo\.deep2\n\n-- Demo\.deep1\n/);
  assert.ok(!c.code.includes('deep3'));
  const s = ctx('step_ok', { stopAt: ['Demo.Counter'] });
  assert.deepEqual(s.stubs, ['Demo.Counter', 'Demo.Counter.ok', 'Demo.Counter.step']);
  assert.deepEqual(s.units, []);
  assert.ok(matchesStopAt('Foo.bar', ['Foo']));
  assert.ok(matchesStopAt('Foo.bar', ['Foo.']));
  assert.ok(!matchesStopAt('Foobar', ['Foo']));
});

test('variable/include commands in scope are shown with the theorem and with definitions', () => {
  assert.equal(ctx('pos_ne_zero').code, [
    '-- the theorem, with the variable/include/omit commands in scope at its declaration',
    'section',
    'variable (n : Nat) (h : 0 < n)\n  {m : Nat}',
    'include h',
    'theorem pos_ne_zero : n ≠ 0',
    'end',
  ].join('\n'));
  assert.deepEqual(ctx('pos_ne_zero').section, ['variable (n : Nat) (h : 0 < n)\n  {m : Nat}', 'include h']);
  assert.match(ctx('double_eq').code, /include h\nomit h in\ntheorem double_eq : double n = 2 \* n\nend$/);
  assert.equal(ctx('outside').code, 'theorem outside (k : Nat) : k = k');
});

test("a definition's reconstructed commands stay in their own section and do not reach the theorem", () => {
  const c = ctx('uses_double');
  assert.equal(c.code, [
    '-- context definitions',
    '-- Demo.double',
    'section',
    'variable (n : Nat) (h : 0 < n)\n  {m : Nat}',
    'include h',
    'def double := n + n',
    'end',
    '',
    '-- the theorem',
    'theorem uses_double (k : Nat) : double k = k + k',
  ].join('\n'));
  // every `section` is closed before the theorem, and the theorem itself has no section commands
  const beforeTheorem = c.code.slice(0, c.code.indexOf('-- the theorem'));
  assert.equal((beforeTheorem.match(/^section$/gm) ?? []).length, (beforeTheorem.match(/^end$/gm) ?? []).length);
  assert.deepEqual(c.section, []);
});

test('a root theorem without source text is an extraction error', () => {
  const atoms = structuredClone(probe.atoms);
  atoms['probe:Demo.step_ok']['code-text'] = null;
  assert.throws(() => buildContext({ atoms }, ROOT, 'probe:Demo.step_ok'), /Demo\.step_ok has no source text/);
  delete atoms['probe:Demo.deep_spec']['code-path'];
  assert.throws(() => buildContext({ atoms }, ROOT, 'probe:Demo.deep_spec'), /no source text/);
});

test('an exact atom name wins over a private name that cleans to the same string', () => {
  const atoms = {
    'probe:Demo.t': { kind: 'theorem', 'code-module': 'Demo' },
    'probe:_private.Other.0.Demo.t': { kind: 'theorem', 'code-module': 'Other' },
  };
  assert.equal(resolveTheorem(atoms, 'probe:Demo.t').key, 'probe:Demo.t');
  assert.equal(resolveTheorem(atoms, 'Demo.t').key, 'probe:Demo.t');
  assert.equal(resolveTheorem(atoms, '_private.Other.0.Demo.t').key, 'probe:_private.Other.0.Demo.t');
  assert.match(resolveTheorem(atoms, 't').error, /matches 2 theorems/);
});

test('a theorem without project dependencies has no context header', () => {
  assert.equal(ctx('str_spec').code, 'theorem str_spec : "a -- b".length = 6');
});

/** An in-memory probe whose source text lives in each atom's `src`. */
function memProbe(decls) {
  const atoms = {};
  for (const [name, d] of Object.entries(decls)) {
    atoms[`probe:${name}`] = {
      kind: d.kind, 'code-path': d.path, 'code-text': { 'lines-start': d.line, 'lines-end': d.line }, src: d.src,
      'type-dependencies': (d.deps ?? []).map((x) => `probe:${x}`), 'term-dependencies': [],
    };
  }
  const reader = { slice: (at) => at.src, sectionContext: () => [] };
  return { probe: { atoms }, reader };
}

test('a dependency reached through a field projection is still ordered first', () => {
  const { probe: p, reader } = memProbe({
    S: { kind: 'structure', path: 'Z.lean', line: 1, src: 'structure S where\n  x : Nat' },
    'S.x': { kind: 'projection', path: 'Z.lean', line: 2, src: '  x : Nat' },
    use: { kind: 'def', path: 'A.lean', line: 1, src: 'def use (s : S) : Nat := s.x', deps: ['S.x'] },
    t: { kind: 'theorem', path: 'A.lean', line: 3, src: 'theorem t (s : S) : use s = s.x := rfl', deps: ['use'] },
  });
  assert.deepEqual(buildContext(p, '.', 'probe:t', { reader }).units, ['S', 'use']);
});

test('source paths outside the project directory are refused', () => {
  const { probe: p } = memProbe({
    t: { kind: 'theorem', path: '../outside.lean', line: 1, src: '' },
  });
  assert.throws(() => buildContext(p, ROOT, 'probe:t'), /outside the project directory/);
});

test('stopAt matches the exact name of a structure field', () => {
  const { probe: p, reader } = memProbe({
    S: { kind: 'structure', path: 'Z.lean', line: 1, src: 'structure S where\n  x : Nat' },
    'S.x': { kind: 'projection', path: 'Z.lean', line: 2, src: '  x : Nat' },
    t: { kind: 'theorem', path: 'A.lean', line: 1, src: 'theorem t (s : S) : s.x = s.x := rfl', deps: ['S.x'] },
  });
  const c = buildContext(p, '.', 'probe:t', { reader, stopAt: ['S.x'] });
  assert.deepEqual(c.stubs, ['S.x']);
  assert.deepEqual(c.units, []);
});
