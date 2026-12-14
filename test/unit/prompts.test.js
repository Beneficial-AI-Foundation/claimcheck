import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';

import { INFORMALIZE_PROMPT, ROUNDTRIP_COMPARE_PROMPT, CLAIMCHECK_PROMPT, NAIVE_PROMPT } from '../../src/prompts.js';

const golden = JSON.parse(readFileSync(new URL('../fixtures/prompts-golden.json', import.meta.url), 'utf-8'));
const lemmas = [{ lemmaName: 'L0', dafnyCode: 'lemma L0(m: int)\n  requires m > 0\n  ensures m >= 0\n{}' }];
const pairs = [{
  requirementIndex: 0, requirement: 'R', lemmaName: 'L0', dafnyCode: lemmas[0].dafnyCode,
  informalization: { naturalLanguage: 'n', preconditions: 'p', postcondition: 'q', scope: 's', strength: 'weak' },
}];

test('Dafny and Lemma* prompts are byte-for-byte unchanged', () => {
  for (const lang of [undefined, 'dafny', 'lemmascript']) {
    const k = lang ?? 'default';
    assert.equal(INFORMALIZE_PROMPT('d', lemmas, lang), golden[k].informalize, `informalize ${k}`);
    assert.equal(ROUNDTRIP_COMPARE_PROMPT('d', pairs, lang), golden[k].compare, `compare ${k}`);
  }
  assert.equal(CLAIMCHECK_PROMPT('d', 'L0', lemmas[0].dafnyCode, 'R'), golden.claimcheck);
  assert.equal(NAIVE_PROMPT('d', 'L0', lemmas[0].dafnyCode, 'R'), golden.naive);
});

test('lean preset uses theorem/hypotheses/conclusion wording', () => {
  const inf = INFORMALIZE_PROMPT('d', lemmas, 'lean');
  assert.match(inf, /Lean 4 verification theorems/);
  assert.match(inf, /## Theorems\n/);
  assert.match(inf, /preconditions \(hypotheses/);
  assert.match(inf, /postconditions \(conclusion/);
  assert.match(inf, /conclusions that mirror hypotheses/);
  assert.match(inf, /describe them only by name and signature/);
  assert.match(inf, /∀ vs ∃/);
  assert.match(inf, /```lean\n/);
  assert.doesNotMatch(inf, /requires\)|ensures\)/);

  const cmp = ROUNDTRIP_COMPARE_PROMPT('d', pairs, 'lean');
  assert.match(cmp, /\*\*Tautology\*\*: conclusion restates the hypotheses \(e\.g\. hypothesis x > 0; conclusion x > 0\)/);
  assert.match(cmp, /\*\*Weakened postcondition\*\*: conclusion says less/);
  assert.match(cmp, /multiple conditions but theorem only captures some/);
  assert.match(cmp, /\*\*Wrong property\*\*: theorem proves/);
  assert.match(cmp, /\*\*Theorem:\*\* L0/);
});
