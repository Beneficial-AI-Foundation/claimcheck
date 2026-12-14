import { test } from 'node:test';
import assert from 'node:assert/strict';
import { fileURLToPath } from 'node:url';
import { readFileSync } from 'node:fs';

import { parseCsv, parseRequirements, globToRegExp, docstringRequirements } from '../../src/lean/requirements.js';
import { loadProbe } from '../../src/lean/probe.js';
import { sourceReader } from '../../src/lean/closure.js';
import { parseStopAt } from '../../src/lean/cli.js';

const ROOT = fileURLToPath(new URL('../fixtures/lean-demo', import.meta.url));

test('parseCsv handles quotes, doubled quotes, embedded newlines and CRLF', () => {
  const rows = parseCsv('a,b\r\n"x, y","say ""hi""\nthere"\r\n\r\nlast,row');
  assert.deepEqual(rows.map((r) => r.fields), [['a', 'b'], ['x, y', 'say "hi"\nthere'], ['last', 'row']]);
  assert.deepEqual(rows.map((r) => r.line), [1, 2, 5]);
  assert.throws(() => parseCsv('a,"open'), /unterminated/);
});

test('parseRequirements: CSV with theorem,requirement header (extra columns ignored)', () => {
  const reqs = parseRequirements(readFileSync(`${ROOT}/requirements.csv`, 'utf-8'), `${ROOT}/requirements.csv`);
  assert.deepEqual(reqs, [
    { theorem: 'Demo.step_ok', requirement: 'Stepping a valid counter keeps its value at most its cap.', source: 'requirements.csv:2' },
    { theorem: 'deep_spec', requirement: 'deep1 adds three, "exactly"\nacross two lines', source: 'requirements.csv:3' },
    { theorem: 'same', requirement: 'ambiguous suffix', source: 'requirements.csv:5' },
  ]);
  const swapped = parseRequirements('Requirement,Theorem\nR1,T1\n', 'x.csv');
  assert.deepEqual(swapped, [{ theorem: 'T1', requirement: 'R1', source: 'x.csv:2' }]);
  assert.throws(() => parseRequirements('name,text\na,b\n', 'x.csv'), /header must contain/);
  assert.throws(() => parseRequirements('theorem,requirement\na,\n', 'x.csv'), /x\.csv:2/);
});

test('parseRequirements: JSON array of {theorem, requirement}', () => {
  const reqs = parseRequirements(readFileSync(`${ROOT}/requirements.json`, 'utf-8'), 'requirements.json');
  assert.equal(reqs.length, 2);
  assert.deepEqual(reqs[1], { theorem: 'priv_spec', requirement: 'Stepping never changes the cap.', source: 'requirements.json[1]' });
  assert.throws(() => parseRequirements('[{"theorem": 1}]', 'r.json'), /r\.json\[0\]/);
  assert.throws(() => parseRequirements('{}', 'r.json'), /JSON array/);
  assert.throws(() => parseRequirements('[{"theorem": "a", "requirement": "  "}]', 'r.json'), /r\.json\[0\]: .*non-empty/);
  assert.throws(() => parseRequirements('[{"theorem": "", "requirement": "x"}]', 'r.json'), /non-empty/);
});

test('globToRegExp', () => {
  const m = (g, p) => globToRegExp(g).test(p);
  assert.ok(m('Demo/**', 'Demo/Spec.lean'));
  assert.ok(m('Demo/**', 'Demo/a/b/Spec.lean'));
  assert.ok(m('**/Spec.lean', 'Spec.lean'));
  assert.ok(m('**/Spec.lean', 'Demo/x/Spec.lean'));
  assert.ok(m('Demo/*.lean', 'Demo/Spec.lean'));
  assert.ok(!m('Demo/*.lean', 'Demo/x/Spec.lean'));
  assert.ok(m('Demo/{Spec,Basic}.lean', 'Demo/Basic.lean'));
  assert.ok(m('Demo/Spe?.lean', 'Demo/Spec.lean'));
  assert.ok(!m('Demo/Spec.lean', 'DemoXSpec.lean'));
});

test('docstringRequirements selects theorems with docstrings, in source order', () => {
  const probe = loadProbe(ROOT);
  const reader = sourceReader(ROOT);
  const all = docstringRequirements(probe, reader);
  assert.deepEqual(all.map((r) => r.theorem), [
    'Demo.pos_ne_zero', 'Demo.docd', 'Demo.step_ok', 'Demo.str_spec', 'Demo.uses_helper', 'Demo.priv_spec',
  ]); // Demo.undocd follows a plain comment and has no docstring
  assert.equal(all[2].requirement, 'Stepping a counter keeps it within its cap.');
  assert.equal(all[2].source, 'docstring Demo/Spec.lean:5');
  assert.equal(all[4].requirement, 'The helper value is `n + 3` (nested /- comment -/ inside).');
  assert.deepEqual(docstringRequirements(probe, reader, { include: ['Demo/Basic.lean'] }), []);
});

test('parseStopAt ignores comments and blank lines', () => {
  assert.deepEqual(parseStopAt(readFileSync(`${ROOT}/stop-at.txt`, 'utf-8')), ['Demo.Counter', 'Demo.deep2']);
});

test('parseCsv rejects malformed quoting', () => {
  assert.throws(() => parseCsv('t,"a"b\n'), /text after a closing quote/);
  assert.throws(() => parseCsv('t,a"b"\n'), /quote inside an unquoted field/);
});

test('wildcards work inside brace alternatives', () => {
  assert.ok(globToRegExp('Demo/{Spe?,Basic}.lean').test('Demo/Spec.lean'));
  assert.ok(globToRegExp('{A/**,B}/x.lean').test('A/y/z/x.lean'));
  assert.ok(!globToRegExp('Demo/{Spe?,Basic}.lean').test('Demo/Sp/c.lean'));
});
