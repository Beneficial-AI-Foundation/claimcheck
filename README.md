# claimcheck

Does a Dafny lemma actually mean what a natural language requirement says? Dafny can verify proofs, but it can't verify meaning. Claimcheck fills that gap.

Someone else (Claude Code, a human, any agent) writes the lemmas and claims "requirement X is covered by lemma Y." Claimcheck verifies that claim via a round-trip: informalize the lemma back to English (without seeing the requirement), then compare.

[Blog post: _claimcheck: Narrowing the Gap between Proof and Intent_](https://midspiral.com/blog/claimcheck-narrowing-the-gap-between-proof-and-intent/).

## Installation

```bash
npm install -g claimcheck
```

or

```bash
npm install
npm link
```

## Modes

### Two-pass mode (default)

Structural separation — different models for informalization and comparison:

```
1. Extract mapped lemmas from claims .dfy file
2. Batch informalize all lemmas (haiku) — does NOT see requirements
3. Batch compare back-translations against requirements (sonnet)
4. Report: confirmed / disputed
```

### Single-prompt mode (`--single-prompt`)

Prompt-level separation — one model does both passes sequentially:

```
1. Extract mapped lemmas from claims .dfy file
2. For each mapping: single LLM call with two-pass prompt
   a. Pass 1: informalize the lemma (before seeing the NL requirement)
   b. Pass 2: compare, check vacuity, flag surprising restrictions
3. Report with richer verdicts: JUSTIFIED / PARTIALLY_JUSTIFIED / NOT_JUSTIFIED / VACUOUS
```

### Claude Code benchmark (`eval/bench-cc.js`)

Same single-prompt approach piped through `claude -p` — no structural or prompt-level separation (the model sees everything at once). Useful for comparing whether look-ahead matters.

## Usage

### File mode (extract lemmas from .dfy)

```bash
# Two-pass audit (default)
claimcheck \
  -m test/integration/mappings/counter.json \
  --dfy test/integration/claims/counter.dfy \
  -d counter

# With explicit module (needed for --verify with module-based .dfy files)
claimcheck \
  -m test/integration/mappings/counter.json \
  --dfy test/integration/claims/counter.dfy \
  --module CounterDomain -d counter --verify

# Single-prompt audit
claimcheck \
  -m test/integration/mappings/counter.json \
  --dfy test/integration/claims/counter.dfy \
  -d counter --single-prompt --json
```

### Stdin mode (pure JSON-in/JSON-out)

Pre-extract your claims and pipe them in:

```bash
echo '{
  "claims": [
    {
      "requirement": "The counter value is always non-negative",
      "lemmaName": "CounterNonNegative",
      "dafnyCode": "lemma CounterNonNegative(m: int)\n  requires Inv(m)\n  ensures m >= 0\n{}"
    }
  ],
  "domain": "counter"
}' | claimcheck --stdin
```

### Library usage

```js
import { claimcheck } from 'claimcheck';

const { results, tokenUsage } = await claimcheck({
  claims: [
    {
      requirement: 'The counter value is always non-negative',
      lemmaName: 'CounterNonNegative',
      dafnyCode: 'lemma CounterNonNegative(m: int)\n  requires Inv(m)\n  ensures m >= 0\n{}',
    },
  ],
  domain: 'counter',
});
```

### Tests and benchmarks

```bash
# Unit tests (no network)
npm test

# All test projects
node test/integration/run-all.js

# Single test project
node test/integration/run-all.js counter

# Run benchmarks
node eval/bench.js --runs 3 --label two-pass
node eval/bench.js --runs 3 --label single-prompt --single-prompt
node eval/bench-cc.js --runs 1 --label cc-sonnet

# Run a single domain or lemma
node eval/bench-cc.js --runs 1 --label test --domain counter
node eval/bench-cc.js --runs 1 --label test --domain counter --lemma CounterNonNegative

# Compare results
node eval/compare.js two-pass single-prompt
node eval/compare.js two-pass cc-sonnet
```

## Lean (with probe-lean)

`claimcheck lean` checks Lean 4 theorems against natural-language requirements. It runs the same two-pass round trip (informalize without seeing the requirement, then compare), with Lean wording in the prompts (hypotheses/conclusion instead of requires/ensures, theorem instead of lemma).

A Lean statement is often unreadable on its own: `c.step.ok` means nothing without `Counter.step` and `Counter.ok`. So claimcheck reads [probe-lean](https://github.com/Beneficial-AI-Foundation/probe-lean) output and puts the definitions the statement depends on in front of it.

### End-to-end example

```bash
# 1. Extract the dependency graph of your Lake project (writes .verilib/probes/lean_<pkg>_<version>.json)
probe-lean extract path/to/project

# 2. Write the requirements: CSV with a theorem,requirement header (or a JSON array of {theorem, requirement})
cat > requirements.csv <<'CSV'
theorem,requirement
MyLib.Counter.step_ok,"Stepping a valid counter never takes its value above its cap."
toPage_toScreen,"For every positive zoom and every rotation, converting a page point to screen space and back gives the original point."
CSV

# 3. Check them
claimcheck lean --probe path/to/project --project path/to/project \
  --requirements requirements.csv \
  --markdown claimcheck.md --json claimcheck.json
```

Or use each theorem's docstring as its requirement:

```bash
claimcheck lean --probe path/to/project --project path/to/project \
  --docstring-requirements --include 'MyLib/Spec/**' --markdown claimcheck.md
```

| Flag | Description |
|------|-------------|
| `--probe <path>` | probe-lean `extract` output: a `lean_*.json` file, or a directory holding one (directly or under `.verilib/probes/`) |
| `--project <dir>` | The Lake project the probe was extracted from (source files are read from here) |
| `--requirements <file>` | CSV with header `theorem,requirement` (other columns ignored), or a JSON array of `{theorem, requirement}`. Names are fully qualified; a unique whole-component suffix (`Counter.step_ok`) is accepted |
| `--docstring-requirements` | Use each theorem's own docstring as its requirement. Selects every theorem with a docstring, or only `--theorems`. The informalizing model does not see the docstring; the comparing model gets it as the requirement |
| `--theorems <a,b,...>` | Only check these theorems |
| `--include <glob>` | Only theorems whose `code-path` matches (repeatable; `**`, `*`, `?`, `{a,b}`) |
| `--budget <chars>` | Context budget: characters of definition text, not counting the `-- <name>` header lines (default 15000; `0` = unlimited) |
| `--max-depth <n>` | Stop the dependency walk at depth n (default: unlimited) |
| `--stop-at <file>` | Reviewed declarations, one name or namespace prefix per line (`#` comments allowed) |
| `--informalize-model`, `--compare-model` | As in Dafny mode (default haiku / sonnet) |
| `--claude-code` | Use `claude -p` instead of the Anthropic API (`ANTHROPIC_API_KEY`, the default) |
| `--batch-size <n>` | Theorems per informalize/compare call (default 4) |
| `--json <file>` | Full results: verdicts, back-translations, the exact artifact sent, context statistics |
| `--markdown <file>` | A report table (theorem, verdict, weakening type, discrepancy, requirement source, context truncated?) plus details of disputed theorems, for `$GITHUB_STEP_SUMMARY` or a PR comment. Without `--json`/`--markdown` it goes to stdout |
| `--domain <name>` | Domain name shown to the models (default: the probe's package name) |
| `--dry-run` | Print the extracted artifacts as JSON and stop, with no model calls. Useful to inspect the context |
| `--fail-on-disputed` | Exit 1 if any theorem is disputed |

Exit codes: `0` normally, `1` with `--fail-on-disputed` when a theorem is disputed, `2` on errors (bad arguments, unreadable inputs, a theorem name that does not resolve or is ambiguous, a failed model call). Errors win over disputes.

### What the models see

For each theorem, claimcheck walks probe-lean's dependency graph starting from the theorem's **type** (its statement, not its proof). It follows the type and term dependencies of definitions, structures, inductives, instances and so on, but never enters another theorem, since a theorem's body is a proof. A field projection stands for its whole structure. Each declaration is sliced from the source by its line range, with comments, docstrings and `decreasing_by` blocks removed, and declarations nested inside another emitted range are dropped. Binders that come from `variable` commands are not in a declaration's own source range, so the `variable`/`include`/`omit` commands in scope (tracked through `namespace`/`section` ... `end`) are shown with the theorem and with any definition that has them, each inside its own `section … end` so they cannot leak into the next declaration. Without them, a statement whose hypothesis comes from `variable (h : p)` + `include h` would read as unconditional. The definitions come dependencies-first, each under a `-- <full name>` line, then the theorem without its proof:

```lean
-- context definitions
-- MyLib.Counter
structure Counter where
  val : Nat
  cap : Nat

-- MyLib.Counter.ok
def Counter.ok (c : Counter) : Prop := c.val ≤ c.cap
...
-- the theorem
theorem step_ok (c : Counter) (h : c.ok) : c.step.ok
```

The prompt tells the informalizer to use these definitions, and to describe a function whose definition is not shown by its name and signature only.

**Budget.** A full closure can be very large, and most of it is far from the statement. Over `--budget`, claimcheck drops the deepest definitions first (ties: the largest first) and lists the dropped names in a final `-- (N further definitions not shown, ...)` line. The models therefore know what is missing, and the report's "context truncated?" column shows that it happened. `--max-depth` is a blunter alternative; definitions it leaves out are also noted, and the column shows them.

**Stop-at.** Declarations listed in `--stop-at` (exact names, or namespace prefixes: `MyLib.Codec` covers `MyLib.Codec.decode`) are not expanded. Each one appears as a one-line `-- reviewed: <name>` stub, so the models see that it exists and has been reviewed elsewhere, and its budget goes to the definitions that still need reading. Use it for a vetted core library, or for definitions whose meaning a previous claimcheck run already established.

### Limitations

claimcheck is a **triage aid, not a gate**. A disputed verdict means "a person should read this statement against this requirement", and it can be wrong, especially when the context was truncated. A confirmed verdict means two models found no discrepancy, which is not a proof that the statement means what the requirement says. In CI, publish the report and let a person decide. Use `--fail-on-disputed` only if your team is ready to triage false alarms. Other limitations:

- Line ranges are whole lines. A declaration that shares a line with another brings that line along.
- Proofs are cut at the first top-level `:=` that does not belong to a `let`/`have` in the statement (or at an equation-style `|` body). This is a lexer-level heuristic, not a Lean parser, so unusual syntax can still cut a statement short. `--dry-run` shows exactly what the models get.
- Only the two-pass mode supports Lean. `--single-prompt` and `--naive` are Dafny-only and refuse other `--lang` values.
- The context is what probe-lean reports: project-internal declarations only. Mathlib and core definitions are described by name. Notation, macros and `local notation` are not dependencies in probe-lean, so the models see the notation as written, not its meaning.
- With `--claude-code`, run from an empty directory so `claude -p` does not pick up a project's `CLAUDE.md`.

The library and `--stdin` mode accept Lean too: pass `options.lang: 'lean'` (or `--lang lean`) and give each claim's text as `code` (an alias of `dafnyCode`).

## Options

| Flag | Description |
|------|-------------|
| `-m, --mapping <path>` | Path to mapping file (JSON: `[{requirement, lemmaName}, ...]`) |
| `--dfy <path>` | Path to claims .dfy file (contains the lemmas) |
| `--module <name>` | Dafny module name (optional; needed for `--verify` with module-based files) |
| `-d, --domain <name>` | Human-readable domain name (default: from `--module` or .dfy filename) |
| `--json` | Output JSON instead of markdown |
| `--single-prompt` | Use single-prompt claimcheck mode (one call per pair) |
| `--model <id>` | Model for single-prompt mode (default: sonnet) |
| `--verify` | Also run dafny verify on each lemma |
| `--informalize-model <id>` | Model for back-translation in two-pass mode (default: haiku) |
| `--compare-model <id>` | Model for comparison in two-pass mode (default: sonnet) |
| `--max-tokens <n>` | Override tokens per API call, including thinking (positive integer) |
| `--stdin` | Read JSON from stdin (pure claimcheck, no file extraction); each claim's code may be given as `dafnyCode` or `code` |
| `--lang <preset>` | Prompt wording: `dafny` (default), `lean`, or `lemma<suffix>` |
| `-v, --verbose` | Verbose API/verification logging |

For library calls, set `options.maxTokens` to apply the same limit. Omit it to keep the model and mode defaults. This option applies to API backends, not `--claude-code`.

## Output

For each mapping entry, one of:

| Status | Meaning |
|--------|---------|
| **confirmed** | Round-trip passed — lemma faithfully expresses the requirement |
| **disputed** | Round-trip failed — discrepancy between lemma meaning and requirement |
| **verify-failed** | Dafny verification failed (only with `--verify` flag) |
| **error** | Lemma not found in source |

In single-prompt mode, disputed results include richer detail: verdict category, vacuity analysis, and surprising restrictions.

## Test Projects

| Project | Claims file | Domain module |
|---------|------------|---------------|
| counter | `test/integration/claims/counter.dfy` | CounterDomain |
| kanban | `test/integration/claims/kanban.dfy` | KanbanDomain |
| colorwheel | `test/integration/claims/colorwheel.dfy` | ColorWheelDomain |
| canon | `test/integration/claims/canon.dfy` | CanonDomain |
| delegation-auth | `test/integration/claims/delegation-auth.dfy` | DelegationAuthDomain |

Each claims file `include`s its domain from `../dafny-replay/`. Mappings in `test/integration/mappings/`.

## Benchmark Results

Accuracy across 5 domains (counter, kanban, colorwheel, canon, delegation-auth) with 36 requirement-lemma pairs, including 8 deliberately bogus lemmas (tautologies, weakened postconditions, narrowed scope):

| Variant | Accuracy | Time/run | API calls/run |
|---------|----------|----------|---------------|
| **Two-pass** (default) | 96.3% (104/108) | ~108s | 2 (batch informalize + batch compare) |
| **Single-prompt** | 86.1% (31/36) | ~353s | 36 (one per pair) |
| **Claude Code** (`bench-cc`) | 69.4% (25/36) | ~693s | 36 (one `claude -p` per pair) |

Two-pass had 3 runs; single-prompt and Claude Code had 1 run each.

Key takeaways:
- Structural separation (two-pass) is both the most accurate and fastest
- The informalize-without-seeing-requirement step prevents anchoring bias
- Batching into 2 API calls vs 36 individual calls gives a ~3x speed advantage
- Claude Code's general-purpose system prompt and lack of structured output hurt both accuracy and speed

## Requirements

- Node.js 18+
- `ANTHROPIC_API_KEY` environment variable (or use `--vertex` / `--bedrock`)
- `dafny` in PATH (only for `--verify`)
- [dafny-replay](https://github.com/metareflection/dafny-replay) cloned as a sibling directory (required for tests and benchmarks — the claims `.dfy` files `include` domain files from `../../dafny-replay/`)

## Backends

By default, claimcheck calls the Anthropic API directly using `ANTHROPIC_API_KEY`. You can route through other backends instead:

- `--vertex` — Vertex AI. Requires `--vertex-project` (or `GOOGLE_CLOUD_PROJECT_ID`); region defaults to `global` (or `GOOGLE_CLOUD_REGION`).
- `--bedrock` — AWS Bedrock. Region defaults to `us-east-1` (or `AWS_REGION`); credentials come from the standard AWS credential chain (env vars, `~/.aws/credentials`, SSO, IMDS). Default model IDs use the `us.` cross-region inference profiles (via bedrock-runtime):
  - informalize: `us.anthropic.claude-haiku-5-5`
  - compare: `us.anthropic.claude-sonnet-5-5`

  Any inference-profile ID (`us.`, `global.`, …) or ARN goes through bedrock-runtime. A bare `anthropic.claude-…` ID goes to the Bedrock Messages-API endpoint instead; a bare `claude-…` ID gets the `anthropic.` prefix. Which route serves a given model depends on your account's model access.

Default models are `claude-haiku-5-5` (informalize) and `claude-sonnet-5-5` (compare, single-prompt, naive). Override any default with `--model`, `--informalize-model`, or `--compare-model`, passing either a full model ID or a tier name (`haiku`, `sonnet`, `opus`) that maps to the latest model on the active backend.

Claude 4.6 and earlier run with `temperature: 0` and a forced tool call. Newer models reject both, so they run with their default sampling and adaptive thinking, `tool_choice: auto` with strict tool use, and one retry if the tool call is missing.
