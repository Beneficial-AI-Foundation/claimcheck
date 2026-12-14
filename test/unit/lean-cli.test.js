import { test } from 'node:test';
import assert from 'node:assert/strict';
import { fileURLToPath } from 'node:url';
import { mkdtempSync, readFileSync, writeFileSync, chmodSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, delimiter } from 'node:path';

import { leanMain, makeBatches } from '../../src/lean/cli.js';
import { claimcheck } from '../../src/claimcheck.js';

const ROOT = fileURLToPath(new URL('../fixtures/lean-demo', import.meta.url));
const tmp = mkdtempSync(join(tmpdir(), 'claimcheck-lean-'));

/** Run leanMain with captured output and a fake claimcheck (no network). */
async function run(args, verdicts = {}) {
  let stdout = '';
  let stderr = '';
  const calls = [];
  const check = async ({ claims, domain, options }) => {
    calls.push({ claims, domain, options });
    if (verdicts.throw) throw new Error('boom');
    return {
      results: claims.map((c) => {
        const disputed = verdicts[c.lemmaName] === 'disputed';
        return {
          requirement: c.requirement,
          lemmaName: c.lemmaName,
          status: disputed ? 'disputed' : 'confirmed',
          ...(disputed ? { discrepancy: 'says | less', weakeningType: 'weakened-postcondition' } : {}),
          informalization: { naturalLanguage: `about ${c.lemmaName}` },
          ...(verdicts[c.lemmaName] === 'incomplete' ? {} : { comparison: { match: !disputed } }),
        };
      }),
      tokenUsage: { input: 10, output: 5 },
    };
  };
  const code = await leanMain(args, { stdout: (s) => { stdout += s; }, stderr: (s) => { stderr += s; }, check });
  return { code, stdout, stderr, calls };
}

const base = ['--probe', ROOT, '--project', ROOT];

test('requirements CSV: resolution errors give exit 2, reports are written', async () => {
  const json = join(tmp, 'out.json');
  const md = join(tmp, 'out.md');
  const r = await run([...base, '--requirements', `${ROOT}/requirements.csv`, '--json', json, '--markdown', md]);
  assert.equal(r.code, 2, r.stderr); // "same" is ambiguous
  assert.equal(r.stdout, '');
  const report = JSON.parse(readFileSync(json, 'utf-8'));
  assert.deepEqual(report.summary, { confirmed: 2, disputed: 0, error: 1 });
  assert.equal(report.domain, 'Demo');
  assert.deepEqual(report.results.map((x) => [x.theorem, x.status]), [
    ['Demo.step_ok', 'confirmed'], ['Demo.deep_spec', 'confirmed'], ['same', 'error'],
  ]);
  assert.match(report.results[2].error, /matches 2 theorems/);
  const text = readFileSync(md, 'utf-8');
  assert.match(text, /\| Theorem \| Verdict \| Weakening type \| Discrepancy \| Requirement source \| Context truncated\? \|/);
  assert.match(text, /\| `Demo\.step_ok` \| confirmed \|  \|  \| requirements\.csv:2 \| no \|/);
  // one claimcheck call per batch, with the lean preset and the generic `code` field
  assert.equal(r.calls.length, 1);
  assert.equal(r.calls[0].options.lang, 'lean');
  assert.ok(r.calls[0].claims[0].code.endsWith('theorem step_ok (c : Counter) (h : c.ok) : c.step.ok'));
});

test('--theorems filters, --fail-on-disputed exits 1, markdown escapes pipes', async () => {
  const r = await run([...base, '--requirements', `${ROOT}/requirements.csv`, '--theorems', 'step_ok,deep_spec', '--fail-on-disputed'],
    { 'Demo.deep_spec': 'disputed' });
  assert.equal(r.code, 1, r.stderr);
  assert.match(r.stdout, /\| `Demo\.deep_spec` \| \*\*disputed\*\* \| weakened-postcondition \| says \\\| less \| requirements\.csv:3 \| no \|/);
  assert.match(r.stdout, /<details><summary><code>Demo\.deep_spec<\/code><\/summary>/);
  const ok = await run([...base, '--requirements', `${ROOT}/requirements.csv`, '--theorems', 'step_ok,deep_spec'], { 'Demo.deep_spec': 'disputed' });
  assert.equal(ok.code, 0, 'disputed is not a failure without --fail-on-disputed');
});

test('--docstring-requirements uses and strips docstrings; --include and --budget apply', async () => {
  const r = await run([...base, '--docstring-requirements', '--include', 'Demo/Spec.lean', '--budget', '40', '--batch-size', '2']);
  assert.equal(r.code, 0, r.stderr);
  assert.equal(r.calls.length, 2);
  const claims = r.calls.flatMap((c) => c.claims);
  assert.deepEqual(claims.map((c) => c.lemmaName), ['Demo.step_ok', 'Demo.str_spec', 'Demo.uses_helper', 'Demo.priv_spec']);
  assert.equal(claims[0].requirement, 'Stepping a counter keeps it within its cap.');
  for (const c of claims) assert.ok(!c.code.includes('/--') && !c.code.includes(c.requirement.slice(0, 20)), c.lemmaName);
  assert.match(r.stdout, /docstring Demo\/Spec\.lean:5 \| yes \(\d+ over budget\) \|/);
});

test('--docstring-requirements with --theorems reports a theorem without docstring as an error', async () => {
  const r = await run([...base, '--docstring-requirements', '--theorems', 'step_ok,deep_spec']);
  assert.equal(r.code, 2);
  assert.match(r.stdout, /`Demo\.deep_spec` \| error \|  \| theorem has no docstring/);
});

test('--stop-at and --max-depth reach the context; --dry-run makes no calls', async () => {
  const r = await run([...base, '--requirements', `${ROOT}/requirements.json`, '--stop-at', `${ROOT}/stop-at.txt`, '--dry-run']);
  assert.equal(r.code, 0, r.stderr);
  assert.equal(r.calls.length, 0);
  const items = JSON.parse(r.stdout);
  assert.deepEqual(items.map((i) => i.theorem), ['Demo.step_ok', 'Demo.priv_spec']);
  assert.deepEqual(items[0].stubs, ['Demo.Counter', 'Demo.Counter.ok', 'Demo.Counter.step']);
  const d = await run([...base, '--requirements', `${ROOT}/requirements.csv`, '--theorems', 'deep_spec', '--max-depth', '1', '--dry-run']);
  assert.match(JSON.parse(d.stdout)[0].code, /^-- context definitions\n-- Demo\.deep1\n/);
});

test('--theorems entries that do not resolve or have no requirement exit 2', async () => {
  const unknown = await run([...base, '--requirements', `${ROOT}/requirements.json`, '--theorems', 'step_ok,nope']);
  assert.equal(unknown.code, 2);
  assert.match(unknown.stdout, /`nope` \| error \|  \| no theorem named "nope" .* \| --theorems \|/);
  const ambiguous = await run([...base, '--requirements', `${ROOT}/requirements.json`, '--theorems', 'step_ok,same']);
  assert.equal(ambiguous.code, 2);
  assert.match(ambiguous.stdout, /`same` \| error \|  \| "same" matches 2 theorems/);
  const uncovered = await run([...base, '--requirements', `${ROOT}/requirements.json`, '--theorems', 'step_ok,deep_spec']);
  assert.equal(uncovered.code, 2);
  assert.match(uncovered.stdout, /`deep_spec` \| error \|  \| no requirement for Demo\.deep_spec in /);
  assert.deepEqual(uncovered.calls[0].claims.map((c) => c.lemmaName), ['Demo.step_ok']);
});

test('a result without its comparison or back-translation is an error, not a verdict', async () => {
  const r = await run([...base, '--requirements', `${ROOT}/requirements.json`, '--fail-on-disputed'], { 'Demo.priv_spec': 'incomplete' });
  assert.equal(r.code, 2);
  assert.match(r.stdout, /`Demo\.priv_spec` \| error \|  \| model output is missing the comparison/);
  assert.match(r.stdout, /`Demo\.step_ok` \| confirmed/);
});

test('a theorem whose probe entry has no source range is an error in --dry-run too', async () => {
  const probeFile = join(tmp, 'norange-probe.json');
  const env = JSON.parse(readFileSync(`${ROOT}/.verilib/probes/lean_Demo_0.1.0.json`, 'utf-8'));
  env.data['probe:Demo.step_ok']['code-text'] = null;
  writeFileSync(probeFile, JSON.stringify(env));
  const r = await run(['--probe', probeFile, '--project', ROOT, '--requirements', `${ROOT}/requirements.json`, '--dry-run']);
  assert.equal(r.code, 2);
  const items = JSON.parse(r.stdout);
  assert.match(items[0].error, /context extraction failed: Demo\.step_ok has no source text/);
  assert.ok(!items[1].error);
});

test('argument and input errors exit 2', async () => {
  assert.equal((await run(['--probe', ROOT])).code, 2);
  assert.equal((await run([...base])).code, 2);
  assert.equal((await run([...base, '--requirements', 'x.csv', '--docstring-requirements'])).code, 2);
  assert.equal((await run([...base, '--docstring-requirements', '--budget', '-3'])).code, 2);
  assert.equal((await run([...base, '--docstring-requirements', '--no-such-flag'])).code, 2);
  assert.equal((await run([...base, '--requirements', join(tmp, 'missing.csv')])).code, 2);
  assert.equal((await run(['--probe', tmp, '--project', ROOT, '--docstring-requirements'])).code, 2);
  assert.equal((await run([...base, '--docstring-requirements', '--include', 'nowhere/**'])).code, 2);
  const failed = await run([...base, '--docstring-requirements', '--theorems', 'step_ok'], { throw: true });
  assert.equal(failed.code, 2);
  assert.match(failed.stdout, /LLM call failed: boom/);
  assert.equal((await run(['--help'])).code, 0);
});

test('claude -p backend gets the prompt on stdin; `code` is accepted as an alias of dafnyCode', async () => {
  // A fake `claude` that records its argv and stdin size, then answers both passes.
  const bin = join(tmp, 'bin');
  const log = join(tmp, 'claude-calls.jsonl');
  await import('node:fs').then((fs) => fs.mkdirSync(bin, { recursive: true }));
  writeFileSync(join(bin, 'claude'), `#!/usr/bin/env node
const fs = require('node:fs');
let input = '';
process.stdin.on('data', (d) => { input += d; });
process.stdin.on('end', () => {
  fs.appendFileSync(${JSON.stringify(log)}, JSON.stringify({ argv: process.argv.slice(2), stdinLength: input.length }) + '\\n');
  const informalize = input.includes('translating them to plain English');
  const out = informalize
    ? { informalizations: [{ lemmaName: 'Demo.big', naturalLanguage: 'n', preconditions: 'p', postcondition: 'q', scope: 's', strength: 'moderate', confidence: 1 }] }
    : { comparisons: [{ requirementIndex: 0, lemmaName: 'Demo.big', match: true, discrepancy: '', weakeningType: 'none', explanation: 'ok' }] };
  process.stdout.write(JSON.stringify({ is_error: false, structured_output: out }));
});
`);
  chmodSync(join(bin, 'claude'), 0o755);
  const oldPath = process.env.PATH;
  process.env.PATH = bin + delimiter + oldPath;
  try {
    const big = 'theorem big : True\n' + '-- padding\n'.repeat(20000); // ~220 KB, over the argv limit
    const { results } = await claimcheck({
      claims: [{ requirement: 'R', lemmaName: 'Demo.big', code: big }],
      domain: 'demo',
      options: { claudeCode: true, lang: 'lean' },
    });
    assert.equal(results[0].status, 'confirmed');
    assert.equal(results[0].dafnyCode, big);
    const calls = readFileSync(log, 'utf-8').trim().split('\n').map((l) => JSON.parse(l));
    assert.equal(calls.length, 2);
    for (const c of calls) {
      assert.ok(c.stdinLength > big.length, 'prompt arrives on stdin');
      assert.ok(c.argv.every((a) => a.length < 10000), 'no large argv entries');
    }
  } finally {
    process.env.PATH = oldPath;
  }
  const missing = await claimcheck({ claims: [{ requirement: 'R', lemmaName: 'X' }], domain: 'd' });
  assert.equal(missing.results[0].status, 'error');
});

test('an ambiguous --theorems entry that is also in the requirements file is reported once', async () => {
  const r = await run([...base, '--requirements', `${ROOT}/requirements.csv`, '--theorems', 'same', '--dry-run']);
  assert.equal(r.code, 2);
  assert.equal(JSON.parse(r.stdout).length, 1);
});

test('theorems with the same name never share a batch', () => {
  const names = (bs) => bs.map((b) => b.map((it) => it.theorem));
  assert.deepEqual(names(makeBatches([{ theorem: 'a' }, { theorem: 'a' }, { theorem: 'b' }], 4)), [['a', 'b'], ['a']]);
  assert.deepEqual(names(makeBatches([{ theorem: 'a' }, { theorem: 'b' }, { theorem: 'c' }], 2)), [['a', 'b'], ['c']]);
});

test('--naive and --single-prompt refuse non-Dafny languages', async () => {
  const claims = [{ requirement: 'r', lemmaName: 't', code: 'theorem t : True' }];
  await assert.rejects(claimcheck({ claims, domain: 'd', options: { lang: 'lean', naive: true } }), /support only Dafny/);
  await assert.rejects(claimcheck({ claims, domain: 'd', options: { lang: 'lean', singlePrompt: true } }), /support only Dafny/);
});
