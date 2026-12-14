/**
 * `claimcheck lean`: check Lean theorems against natural-language requirements,
 * with statement context extracted from probe-lean output.
 *
 * Exit codes: 0 normally; 1 with --fail-on-disputed when any theorem is
 * disputed; 2 on errors (bad arguments, unreadable inputs, a theorem that
 * cannot be resolved, an LLM call that failed).
 */
import { parseArgs } from 'node:util';
import { readFileSync, writeFileSync, statSync } from 'node:fs';
import { resolve } from 'node:path';

import { claimcheck } from '../claimcheck.js';
import { loadProbe, resolveTheorem, cleanName } from './probe.js';
import { buildContext, sourceReader, docstringAt } from './closure.js';
import { loadRequirements, docstringRequirements, matchesAnyGlob } from './requirements.js';
import { renderMarkdown, summarize } from './report.js';

export const DEFAULT_BUDGET = 15000;
export const DEFAULT_BATCH_SIZE = 4;

const USAGE = `Usage: claimcheck lean --probe <lean_*.json | dir> --project <lake project dir>
                      (--requirements <file> | --docstring-requirements) [options]

Requirements:
  --requirements <file>        CSV with header theorem,requirement, or JSON array of
                               {theorem, requirement}. Theorem names are fully qualified;
                               a unique suffix (e.g. Foo.bar_spec) is accepted.
  --docstring-requirements     Use each theorem's own docstring as its requirement (the
                               docstring is stripped from what the informalizer sees).
                               Checks every theorem with a docstring, or only --theorems.

Selection:
  --theorems <a,b,...>         Only these theorems (names or unique suffixes)
  --include <glob>             Only theorems whose code-path matches (repeatable),
                               e.g. 'MyLib/Spec/**'

Context:
  --budget <chars>             Context budget in characters of definition text, not counting
                               the "-- <name>" header lines (default ${DEFAULT_BUDGET}; 0 = unlimited).
                               Over budget, the deepest definitions are dropped first and
                               named in a note.
  --max-depth <n>              Stop the dependency walk at depth n (default: unlimited)
  --stop-at <file>             Reviewed declarations, one name or namespace prefix per line
                               (# comments allowed). They appear as "-- reviewed: <name>"
                               stubs and are not expanded.

Models:
  --informalize-model <id>     Back-translation model (default: haiku)
  --compare-model <id>         Comparison model (default: sonnet)
  --claude-code                Use Claude Code (claude -p) instead of the Anthropic API
                               (default: Anthropic API with ANTHROPIC_API_KEY)
  --batch-size <n>             Theorems per informalize/compare call (default ${DEFAULT_BATCH_SIZE})

Output:
  --json <out.json>            Write the full results as JSON
  --markdown <out.md>          Write a Markdown report table (for a step summary or PR comment)
                               Without --json/--markdown the Markdown report goes to stdout.
  --domain <name>              Domain name shown to the models (default: probe source package)
  --dry-run                    Print the extracted artifacts as JSON and exit; no LLM calls
  --fail-on-disputed           Exit 1 if any theorem is disputed
  -v, --verbose                Verbose logging
  -h, --help                   Show this help

Exit codes: 0 ok; 1 disputed (with --fail-on-disputed); 2 errors.`;

class UsageError extends Error {}

function positiveInt(v, flag, { allowZero = false } = {}) {
  if (v === undefined) return undefined;
  const n = Number(v);
  if (!Number.isSafeInteger(n) || n < 0 || (!allowZero && n === 0)) {
    throw new UsageError(`${flag} must be a ${allowZero ? 'non-negative' : 'positive'} integer`);
  }
  return n;
}

function splitList(v) {
  return (v ?? '').split(',').map((s) => s.trim()).filter(Boolean);
}

/** Read a stop-at file: one entry per line, `#` starts a comment. */
export function parseStopAt(text) {
  return text.split('\n').map((l) => l.replace(/#.*/, '').trim()).filter(Boolean);
}

/**
 * Parse the `lean` subcommand's arguments.
 * @param {string[]} argv - arguments after `lean`
 */
export function parseLeanArgs(argv) {
  const { values, positionals } = parseArgs({
    args: argv,
    options: {
      probe: { type: 'string' },
      project: { type: 'string' },
      requirements: { type: 'string' },
      'docstring-requirements': { type: 'boolean', default: false },
      theorems: { type: 'string' },
      include: { type: 'string', multiple: true },
      budget: { type: 'string' },
      'max-depth': { type: 'string' },
      'stop-at': { type: 'string' },
      'informalize-model': { type: 'string' },
      'compare-model': { type: 'string' },
      'claude-code': { type: 'boolean', default: false },
      'batch-size': { type: 'string' },
      json: { type: 'string' },
      markdown: { type: 'string' },
      domain: { type: 'string' },
      'dry-run': { type: 'boolean', default: false },
      'fail-on-disputed': { type: 'boolean', default: false },
      verbose: { type: 'boolean', short: 'v', default: false },
      help: { type: 'boolean', short: 'h', default: false },
    },
    allowPositionals: true,
    strict: true,
  });
  if (values.help) return { help: true };
  if (positionals.length) throw new UsageError(`unexpected argument: ${positionals[0]}`);
  if (!values.probe) throw new UsageError('--probe is required');
  if (!values.project) throw new UsageError('--project is required');
  if (!!values.requirements === values['docstring-requirements']) {
    throw new UsageError('pass exactly one of --requirements <file> or --docstring-requirements');
  }
  return {
    probe: values.probe,
    project: values.project,
    requirements: values.requirements,
    docstringRequirements: values['docstring-requirements'],
    theorems: splitList(values.theorems),
    include: values.include ?? [],
    budget: positiveInt(values.budget, '--budget', { allowZero: true }) ?? DEFAULT_BUDGET,
    maxDepth: positiveInt(values['max-depth'], '--max-depth') ?? 0,
    stopAtFile: values['stop-at'],
    informalizeModel: values['informalize-model'],
    compareModel: values['compare-model'],
    claudeCode: values['claude-code'],
    batchSize: positiveInt(values['batch-size'], '--batch-size') ?? DEFAULT_BATCH_SIZE,
    json: values.json,
    markdown: values.markdown,
    domain: values.domain,
    dryRun: values['dry-run'],
    failOnDisputed: values['fail-on-disputed'],
    verbose: values.verbose,
  };
}

/**
 * Turn the requirement source into work items: one per (theorem, requirement),
 * each either resolved to an atom key or carrying an error.
 */
export function collectItems(args, probe, reader) {
  const items = [];
  const atoms = probe.atoms;
  const resolved = args.theorems.map((t) => ({ t, r: resolveTheorem(atoms, t) }));
  const wanted = new Map(); // atom key -> the --theorems entry that named it
  const theoremErrors = [];
  for (const { t, r } of resolved) {
    if (r.error) theoremErrors.push({ theorem: t, requirement: '', requirementSource: '--theorems', error: r.error });
    else wanted.set(r.key, t);
  }
  const selected = (key) => {
    const at = atoms[key];
    if (!matchesAnyGlob(at['code-path'] ?? '', args.include)) return false;
    return !args.theorems.length || wanted.has(key);
  };

  if (args.requirements) {
    const covered = new Set();
    for (const row of loadRequirements(args.requirements)) {
      const r = resolveTheorem(atoms, row.theorem);
      if (r.error) {
        // With --theorems, an unresolvable row is either not asked for or already
        // reported from the --theorems list.
        if (args.theorems.length) continue;
        items.push({ theorem: row.theorem, requirement: row.requirement, requirementSource: row.source, error: r.error });
        continue;
      }
      if (!selected(r.key)) continue;
      covered.add(r.key);
      items.push({ theorem: cleanName(r.key, atoms[r.key]), key: r.key, requirement: row.requirement, requirementSource: row.source });
    }
    // Every --theorems entry must resolve and have a requirement in the file.
    items.push(...theoremErrors);
    for (const [key, t] of wanted) {
      if (!covered.has(key) && matchesAnyGlob(atoms[key]['code-path'] ?? '', args.include)) {
        items.push({ theorem: t, requirement: '', requirementSource: '--theorems', error: `no requirement for ${cleanName(key, atoms[key])} in ${args.requirements}` });
      }
    }
    return items;
  }

  // --docstring-requirements
  if (args.theorems.length) {
    for (const { t, r } of resolved) {
      if (r.error) { items.push({ theorem: t, requirement: '', requirementSource: 'docstring', error: r.error }); continue; }
      const at = atoms[r.key];
      if (!matchesAnyGlob(at['code-path'] ?? '', args.include)) continue;
      const ct = at['code-text'];
      const doc = ct && at['code-path'] ? docstringAt(reader.lines(at['code-path']), ct['lines-start'], ct['lines-end']) : null;
      const name = cleanName(r.key, at);
      const source = `docstring ${at['code-path']}:${ct?.['lines-start'] ?? '?'}`;
      if (!doc) items.push({ theorem: name, requirement: '', requirementSource: source, error: 'theorem has no docstring' });
      else items.push({ theorem: name, key: r.key, requirement: doc, requirementSource: source });
    }
    return items;
  }
  for (const d of docstringRequirements(probe, reader, { include: args.include })) {
    items.push({ theorem: d.theorem, key: d.key, requirement: d.requirement, requirementSource: d.source });
  }
  return items;
}

/**
 * Run `claimcheck lean`. Returns the exit code; never calls process.exit.
 *
 * @param {string[]} argv - arguments after `lean`
 * @param {{ stdout?: (s: string) => void, stderr?: (s: string) => void, check?: Function }} [io]
 *   `check` replaces the claimcheck library call (for tests).
 */
export async function leanMain(argv, io = {}) {
  const out = io.stdout ?? ((s) => process.stdout.write(s));
  const err = io.stderr ?? ((s) => process.stderr.write(s));
  const check = io.check ?? claimcheck;

  let args;
  try {
    args = parseLeanArgs(argv);
  } catch (e) {
    err(`claimcheck lean: ${e.message}\n\n${USAGE}\n`);
    return 2;
  }
  if (args.help) { err(USAGE + '\n'); return 0; }

  try {
    const projectRoot = resolve(args.project);
    if (!statSync(projectRoot).isDirectory()) throw new Error(`--project ${args.project} is not a directory`);
    const probe = loadProbe(resolve(args.probe));
    const reader = sourceReader(projectRoot);
    const stopAt = args.stopAtFile ? parseStopAt(readFileSync(args.stopAtFile, 'utf-8')) : [];
    const domain = args.domain ?? probe.source.package ?? 'lean';

    const items = collectItems(args, probe, reader);
    if (items.length === 0) {
      err('claimcheck lean: no theorems selected (check --theorems/--include, or that theorems have docstrings)\n');
      return 2;
    }

    for (const it of items) {
      if (it.error) continue;
      try {
        it.context = buildContext(probe, projectRoot, it.key, { budget: args.budget, maxDepth: args.maxDepth, stopAt, reader });
      } catch (e) {
        it.error = `context extraction failed: ${e.message}`;
      }
    }

    const ready = items.filter((it) => !it.error);
    err(`[claimcheck lean] ${items.length} theorem(s), ${ready.length} ready, ${items.length - ready.length} error(s); budget ${args.budget || 'unlimited'}\n`);
    if (args.verbose) {
      for (const it of ready) {
        err(`  ${it.theorem}: ${it.context.code.length} chars, ${it.context.units.length} decls, ${it.context.truncated.length} dropped\n`);
      }
    }

    if (args.dryRun) {
      out(JSON.stringify(items.map((it) => ({
        theorem: it.theorem,
        requirement: it.requirement,
        requirementSource: it.requirementSource,
        ...(it.error ? { error: it.error } : {
          codePath: it.context.codePath, line: it.context.line, code: it.context.code,
          contextChars: it.context.contextChars, truncated: it.context.truncated, beyondMaxDepth: it.context.beyondMaxDepth, stubs: it.context.stubs,
        }),
      })), null, 2) + '\n');
      return items.some((it) => it.error) ? 2 : 0;
    }

    if (!args.claudeCode && !process.env.ANTHROPIC_API_KEY && !io.check) {
      err('claimcheck lean: ANTHROPIC_API_KEY is not set (or pass --claude-code)\n');
      return 2;
    }

    const options = {
      lang: 'lean',
      claudeCode: args.claudeCode,
      verbose: args.verbose,
      ...(args.informalizeModel ? { informalizeModel: args.informalizeModel } : {}),
      ...(args.compareModel ? { compareModel: args.compareModel } : {}),
      log: args.verbose ? (m) => err(m + '\n') : undefined,
    };

    const tokenUsage = { input: 0, output: 0 };
    const batches = makeBatches(ready, args.batchSize);
    for (const [b, batch] of batches.entries()) {
      err(`[claimcheck lean] batch ${b + 1}/${batches.length}: ${batch.map((it) => it.theorem).join(', ')}\n`);
      try {
        const { results, tokenUsage: tu } = await check({
          claims: batch.map((it) => ({ requirement: it.requirement, lemmaName: it.theorem, code: it.context.code })),
          domain,
          options,
        });
        tokenUsage.input += tu?.input ?? 0;
        tokenUsage.output += tu?.output ?? 0;
        const pool = [...results];
        for (const it of batch) {
          const i = pool.findIndex((r) => r.lemmaName === it.theorem && r.requirement === it.requirement);
          if (i < 0) { it.error = 'no result returned for this theorem'; continue; }
          it.result = pool.splice(i, 1)[0];
        }
      } catch (e) {
        for (const it of batch) it.error = `LLM call failed: ${e.message}`;
      }
    }

    const results = items.map((it) => toResult(it));
    const summary = summarize(results);
    const report = {
      tool: 'claimcheck lean',
      domain,
      probe: probe.path,
      options: { budget: args.budget, maxDepth: args.maxDepth, stopAt, batchSize: args.batchSize, claudeCode: args.claudeCode },
      summary,
      results,
      tokenUsage,
    };

    const md = renderMarkdown(report);
    if (args.json) writeFileSync(args.json, JSON.stringify(report, null, 2) + '\n');
    if (args.markdown) writeFileSync(args.markdown, md);
    if (!args.json && !args.markdown) out(md);
    err(`[claimcheck lean] confirmed ${summary.confirmed}, disputed ${summary.disputed}, errors ${summary.error}\n`);

    if (summary.error) return 2;
    if (args.failOnDisputed && summary.disputed) return 1;
    return 0;
  } catch (e) {
    err(`claimcheck lean: ${e.message}\n`);
    if (args.verbose && e.stack) err(e.stack + '\n');
    return 2;
  }
}

/**
 * Split items into batches of at most `size`. Results are matched to items by
 * theorem name, so two theorems with the same name (private declarations in
 * different files) never share a batch.
 */
export function makeBatches(items, size) {
  const batches = [];
  for (const it of items) {
    const b = batches.find((x) => x.length < size && !x.some((y) => y.theorem === it.theorem));
    if (b) b.push(it); else batches.push([it]);
  }
  return batches;
}

function toResult(it) {
  const base = {
    theorem: it.theorem,
    requirement: it.requirement,
    requirementSource: it.requirementSource,
    codePath: it.context?.codePath,
    line: it.context?.line,
  };
  const context = it.context && {
    chars: it.context.code.length,
    contextChars: it.context.contextChars,
    units: it.context.units.length,
    truncated: it.context.truncated,
    beyondMaxDepth: it.context.beyondMaxDepth,
    stubs: it.context.stubs,
    skippedTheorems: it.context.skippedTheorems.length,
  };
  if (it.error || !it.result || it.result.status === 'error') {
    return { ...base, status: 'error', error: it.error ?? it.result?.error ?? 'unknown error', context, code: it.context?.code };
  }
  const r = it.result;
  // claimcheck() turns a missing comparison into a dispute; here that is a model-output error.
  const missing = [!r.informalization && 'back-translation', !r.comparison && 'comparison'].filter(Boolean);
  if (missing.length) {
    return { ...base, status: 'error', error: `model output is missing the ${missing.join(' and ')} for this theorem`, context, code: it.context.code };
  }
  return {
    ...base,
    status: r.status,
    weakeningType: r.weakeningType ?? r.comparison?.weakeningType ?? 'none',
    discrepancy: r.discrepancy ?? r.comparison?.discrepancy ?? '',
    informalization: r.informalization,
    comparison: r.comparison,
    context,
    code: it.context.code,
  };
}
