/**
 * Statement context for a Lean theorem, from probe-lean output.
 *
 * probe-lean gives every project declaration its kind, its one-level
 * project-internal type and term dependencies, a source path and a line range.
 * This module adds what the informalizer needs on top of that:
 *
 *   - the transitive closure from the theorem's TYPE: a breadth-first walk that
 *     starts at the theorem's type dependencies and follows type and term
 *     dependencies of non-theorem declarations (definitions, structures,
 *     inductives, instances, ...). Theorems are never entered: their bodies are
 *     proofs, and their statements are not part of what this theorem says;
 *   - source slicing by line range, with comments and docstrings stripped,
 *     `decreasing_by` blocks dropped, and the root theorem's proof removed;
 *   - de-duplication: a field projection is replaced by its structure, ranges
 *     nested in another emitted range are dropped;
 *   - dependency-first ordering;
 *   - limits: `maxDepth` stops the walk (the cut is noted), `budget` (characters) drops the
 *     deepest declarations first and names them in a trailing note, and
 *     `stopAt` replaces reviewed declarations with a one-line stub.
 *
 * Ranges are whole lines, so a line shared by two declarations is emitted with
 * both. That is rare in practice and harmless for the informalizer.
 */
import { readFileSync, realpathSync } from 'node:fs';
import { relative, resolve, isAbsolute } from 'node:path';

import { cleanName, typeDeps, termDeps, isGenerated } from './probe.js';

const SKIP_KINDS = new Set(['theorem']);
const STRUCT_KINDS = new Set(['structure', 'class']);
const OPEN = '([{⟨⦃';
const CLOSE = ')]}⟩⦄';
// Characters that can end an identifier, so `'` after them is a prime, not a char literal.
const IDCH = /[\p{L}\p{N}_'.!?\u2080-\u209c\u1d49-\u1d6a]/u;

// ---------------------------------------------------------------------------
// Lexing
// ---------------------------------------------------------------------------

/**
 * Split Lean source into code, comment, string, char-literal and quoted
 * identifier (`«…»`) segments.
 * Handles nested block comments (`/- -/`, docstrings `/-- -/`, module docs
 * `/-! -/`), line comments, escaped and raw strings (`r"…"`, `r#"…"#`), and
 * char literals (a `'` right after an identifier character is a prime).
 *
 * @param {string} src
 * @returns {{ type: 'code'|'comment'|'string'|'char'|'ident', start: number, end: number }[]}
 */
export function lex(src) {
  const segs = [];
  const n = src.length;
  let code = 0; // start of the pending code segment
  const push = (type, start, end) => {
    if (code < start) segs.push({ type: 'code', start: code, end: start });
    segs.push({ type, start, end });
    code = end;
  };
  let i = 0;
  while (i < n) {
    if (src[i] === '«') {
      // A quoted identifier («a--b», «x := y») is opaque: no comments or literals inside.
      const j = src.indexOf('»', i + 1);
      const e = j < 0 ? n : j + 1;
      push('ident', i, e);
      i = e;
      continue;
    }
    if (src.startsWith('/-', i)) {
      const s = i;
      let d = 0;
      while (i < n) {
        if (src.startsWith('/-', i)) { d++; i += 2; }
        else if (src.startsWith('-/', i)) { d--; i += 2; if (d === 0) break; }
        else i++;
      }
      push('comment', s, i);
      continue;
    }
    if (src.startsWith('--', i)) {
      const j = src.indexOf('\n', i);
      const e = j < 0 ? n : j;
      push('comment', i, e);
      i = e;
      continue;
    }
    const c = src[i];
    const prevId = i > 0 && IDCH.test(src[i - 1]);
    if (c === 'r' && !prevId) {
      const m = /^r(#*)"/.exec(src.slice(i, i + 32));
      if (m) {
        const close = '"' + m[1];
        const j = src.indexOf(close, i + m[0].length);
        const e = j < 0 ? n : j + close.length;
        push('string', i, e);
        i = e;
        continue;
      }
    }
    if (c === '"') {
      let j = i + 1;
      while (j < n && src[j] !== '"') j += src[j] === '\\' ? 2 : 1;
      const e = Math.min(j + 1, n);
      push('string', i, e);
      i = e;
      continue;
    }
    if (c === "'" && !prevId) {
      const m = /^'(\\(?:u\{[0-9a-fA-F]+\}|x[0-9a-fA-F]{2}|.)|[^'\\\n])'/u.exec(src.slice(i, i + 16));
      if (m) { push('char', i, i + m[0].length); i += m[0].length; continue; }
    }
    i++;
  }
  if (code < n) segs.push({ type: 'code', start: code, end: n });
  return segs;
}

/**
 * Remove comments but keep the layout: a block comment becomes one space plus
 * the line breaks it contained (so tokens on either side stay apart and line
 * numbers are preserved), a line comment disappears up to its line break.
 */
export function blankComments(src) {
  return lex(src).map((g) => {
    const t = src.slice(g.start, g.end);
    if (g.type !== 'comment') return t;
    return t.startsWith('--') ? '' : ' ' + '\n'.repeat((t.match(/\n/g) ?? []).length);
  }).join('');
}

/**
 * Same length and line breaks as `src`, with the inside of comments, strings
 * and char literals replaced by spaces. Keyword and bracket searches on the
 * result cannot be fooled by literal text.
 */
export function maskLiterals(src) {
  return lex(src).map((g) => {
    const t = src.slice(g.start, g.end);
    if (g.type === 'code') return t;
    // A quoted identifier stays one identifier-like word.
    if (g.type === 'ident') return t[0] + 'x'.repeat(Math.max(0, t.length - 2)) + (t.length > 1 ? t[t.length - 1] : '');
    const inner = t.replace(/[^\n]/g, ' ');
    return g.type === 'comment' ? inner : t[0] + inner.slice(1, -1) + t[t.length - 1];
  }).join('');
}

// ---------------------------------------------------------------------------
// Text processing
// ---------------------------------------------------------------------------

/**
 * Remove Lean comments (line, nested block, docstrings, module docs), keeping
 * string and char literals intact. Trailing whitespace and blank lines are removed.
 *
 * @param {string} src
 * @returns {string}
 */
export function stripComments(src) {
  const blanked = blankComments(src);
  // Whitespace cleanup (trailing spaces, blank lines) applies only outside
  // string literals: a multi-line string keeps its exact contents.
  const out = [];
  let buf = '';
  const flush = () => {
    out.push(buf.replace(/[ \t]+\n/g, '\n').replace(/\n(?:[ \t]*\n)+/g, '\n'));
    buf = '';
  };
  for (const g of lex(blanked)) {
    const t = blanked.slice(g.start, g.end);
    if (g.type === 'string') { flush(); out.push(t); } else buf += t;
  }
  flush();
  return out.join('').replace(/^(?:[ \t]*\n)+/, '').trimEnd();
}

const wordAt = (m, i, w) => m.startsWith(w, i) && !(i > 0 && IDCH.test(m[i - 1])) && !IDCH.test(m[i + w.length] ?? '');

/**
 * Index where a declaration's body starts: the first `:=` at bracket depth 0
 * that does not belong to a `let`/`have` in the statement, or, if the
 * statement has no top-level `match`, the first line that starts an
 * equation-style body (`| pat => ...`). Literals and comments are ignored.
 * Returns -1 if there is none.
 */
export function topLevelAssign(txt) {
  const m = maskLiterals(txt);
  let d = 0;
  let pendingLet = 0;
  let sawMatch = false;
  let letEquations = false;
  for (let i = 0; i < m.length; i++) {
    const c = m[i];
    if (OPEN.includes(c)) d++;
    else if (CLOSE.includes(c)) d--;
    else if (d !== 0) continue;
    else if (m.startsWith(':=', i)) {
      if (pendingLet > 0) { pendingLet--; i++; continue; }
      return i;
    } else if (['let', 'have', 'letI', 'haveI'].some((w) => wordAt(m, i, w))) pendingLet++;
    else if (wordAt(m, i, 'match')) sawMatch = true;
    else if (c === '|' && pendingLet > 0 && /^\|[^|\n]*=>/.test(m.slice(i, i + 200))) {
      // `let f : T | pat => …` on one line: equations of the pending `let`.
      pendingLet--;
      letEquations = true;
    }
    else if (c === '\n' && !sawMatch && /^\n[ \t]*\|(?![>|])/.test(m.slice(i, i + 200))) {
      // Equations that define a `let` in the statement belong to the statement.
      if (pendingLet > 0) { pendingLet--; letEquations = true; } else if (!letEquations) return i;
    }
  }
  return -1;
}

/** Drop a theorem's proof: everything from where its body starts (see topLevelAssign). */
export function stripProof(txt) {
  const k = topLevelAssign(txt);
  return k >= 0 ? txt.slice(0, k).trimEnd() : txt;
}

/**
 * Drop `decreasing_by` blocks: the keyword (outside literals), the rest of its
 * line, and the following lines indented deeper than the line it is on.
 */
export function stripDecreasing(txt) {
  const lines = txt.split('\n');
  const masked = maskLiterals(txt).split('\n');
  const out = [];
  for (let i = 0; i < lines.length; i++) {
    const line = lines[i];
    const m = /(?<![\p{L}\p{N}_'.!?])decreasing_by(?![\p{L}\p{N}_'.!?])/u.exec(masked[i]);
    if (!m) { out.push(line); continue; }
    const indent = line.length - line.trimStart().length;
    const head = line.slice(0, m.index).trimEnd();
    if (head.trim()) out.push(head);
    while (i + 1 < lines.length) {
      const next = lines[i + 1];
      const ni = next.length - next.trimStart().length;
      if (next.trim() === '' || ni > indent) i++;
      else break;
    }
  }
  return out.join('\n');
}

// ---------------------------------------------------------------------------
// Section context (`variable` / `include` / `omit`)
// ---------------------------------------------------------------------------

const SCOPE_OPEN = /^(?:@\[[^\]]*\]\s*)?(?:(?:public|private|noncomputable)\s+)*section\b|^namespace\s|^mutual\b/;
const SCOPE_CMD = /^(variable|include|omit)\b/;
// Commands that can take an `in` suffix and so may sit between `omit … in` and its declaration.
const IN_CMD = /^(?:variable|include|omit|open|set_option|attribute)\b/;
const DECL_START = /^(?:@\[|(?:(?:private|protected|public|noncomputable|partial|unsafe|nonrec)\s+)*(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|example|opaque|axiom)\b)/;

/**
 * The `variable`, `include` and `omit` commands in scope at each line of a
 * file. A theorem's source slice does not show the binders these add, so
 * without them a conditional statement (`variable (h : p)` + `include h`)
 * reads as unconditional.
 *
 * Scopes are tracked with `namespace`/`section`/`mutual` ... `end`. A command
 * runs over its following lines that are indented deeper than it. `omit … in`
 * and `include … in` apply only to the declaration that follows them.
 *
 * @param {string[]} fileLines
 * @returns {(line: number) => string[]} commands in scope before a 1-based line
 */
export function sectionScopes(fileLines) {
  const text = blankComments(fileLines.join('\n')).split('\n');
  const masked = maskLiterals(text.join('\n')).split('\n');
  const stack = [[]];
  const snaps = []; // { line, active }
  const prefixes = []; // `omit … in` / `include … in`: { from, to, cmd }; its declaration starts on a line in [from, to] (1-based)
  const snapshot = (line) => snaps.push({ line, active: stack.flat() });

  // A command starting on line i runs over deeper-indented lines that do not
  // start a declaration, up to a top-level `in` (which scopes it to one declaration).
  const scanCommand = (i) => {
    const indent = masked[i].length - masked[i].trimStart().length;
    const parts = [];
    let last = i;
    let inLine = -1;
    let inEnd = -1;
    let d = 0;
    for (let j = i; j < masked.length && inLine < 0; j++) {
      const m = masked[j];
      if (j > i) {
        if (!m.trim()) continue;
        if (m.length - m.trimStart().length <= indent || DECL_START.test(m.trimStart())) break;
      }
      last = j;
      let end = m.length;
      for (let k = 0; k < m.length; k++) {
        if (OPEN.includes(m[k])) d++;
        else if (CLOSE.includes(m[k])) d--;
        else if (d === 0 && wordAt(m, k, 'in')) { inLine = j; inEnd = end = k + 2; break; }
      }
      const piece = text[j].slice(0, end).trimEnd();
      parts.push(j === i ? piece.trimStart() : piece);
    }
    return { parts, last, inLine, inEnd };
  };

  // The 0-based line where the declaration after an `… in` starts: skip blank
  // lines and further `… in` commands (`omit b in`, `open Nat in`).
  const declStart = (n) => {
    for (;;) {
      while (n < masked.length && !masked[n].trim()) n++;
      if (n >= masked.length || !IN_CMD.test(masked[n].trimStart())) return n;
      const c = scanCommand(n);
      if (c.inLine < 0 || masked[c.inLine].slice(c.inEnd).trim()) return c.inLine < 0 ? n : c.inLine;
      n = c.inLine + 1;
    }
  };

  for (let i = 0; i < masked.length; i++) {
    const t = masked[i].trimStart();
    if (!t) continue;
    if (SCOPE_OPEN.test(t)) { stack.push([]); snapshot(i + 1); continue; }
    if (/^end\b/.test(t)) { if (stack.length > 1) stack.pop(); snapshot(i + 1); continue; }
    if (!SCOPE_CMD.test(t)) continue;
    const { parts, last, inLine, inEnd } = scanCommand(i);
    // Keep the line breaks: a multi-line string literal must stay as written.
    const cmd = parts.join('\n');
    i = last;
    if (inLine >= 0) {
      // One declaration only. It starts on the same line, or on the next line
      // with code after any further `… in` commands; its range may start
      // earlier, at a docstring or attributes.
      if (masked[inLine].slice(inEnd).trim()) prefixes.push({ from: inLine + 1, to: inLine + 1, cmd });
      else prefixes.push({ from: inLine + 2, to: declStart(inLine + 1) + 1, cmd });
      continue;
    }
    stack[stack.length - 1].push(cmd);
    snapshot(i + 1);
  }
  return (line) => {
    let best = null;
    for (const s of snaps) {
      if (s.line < line) best = s;
      else break;
    }
    const active = best ? best.active : [];
    const prefix = prefixes.filter((p) => line >= p.from && line <= p.to).map((p) => p.cmd);
    return prefix.length ? [...active, ...prefix] : active;
  };
}

/**
 * The docstring of a declaration: a leading `/-- ... -/` in its source slice
 * (optionally after `@[...]` attributes), else one that ends on the line just
 * before the slice. Returns the docstring text with whitespace collapsed, or null.
 *
 * @param {string[]} fileLines - the whole file, split on '\n'
 * @param {number} start - 1-based first line of the declaration
 * @param {number} end - 1-based last line of the declaration
 */
export function docstringAt(fileLines, start, end) {
  const slice = fileLines.slice(start - 1, end).join('\n');
  const lead = /^\s*(?:@\[[^\]]*\]\s*)*\/--/.exec(slice);
  let text = null;
  if (lead) {
    text = readBlock(slice, lead[0].length - 3);
  } else {
    // The last comment before `start`, with only whitespace between. It counts
    // only if it is a docstring (`/--`), not a plain comment or a module doc.
    const { src, segs, lineOffsets } = lexedFile(fileLines);
    const offset = lineOffsets[Math.max(0, start - 1)];
    let k = segs.findLastIndex((g) => g.start < offset);
    while (k >= 0 && segs[k].type === 'code' && !src.slice(segs[k].start, Math.min(segs[k].end, offset)).trim()) k--;
    const g = segs[k];
    const c = g?.type === 'comment' && g.end <= offset ? src.slice(g.start, g.end) : '';
    if (c.startsWith('/--') && !c.startsWith('/--/') && c.endsWith('-/')) text = c.slice(3, -2);
  }
  if (text == null) return null;
  const clean = text.replace(/\s+/g, ' ').trim();
  return clean || null;
}

const lexCache = new WeakMap();

/** A file's text, lexer segments and line start offsets, computed once per file. */
function lexedFile(fileLines) {
  let f = lexCache.get(fileLines);
  if (!f) {
    const src = fileLines.join('\n');
    const lineOffsets = [0];
    for (const l of fileLines) lineOffsets.push(lineOffsets[lineOffsets.length - 1] + l.length + 1);
    f = { src, segs: lex(src), lineOffsets };
    lexCache.set(fileLines, f);
  }
  return f;
}

/** Body of the nested block comment that starts at `at` (which points at `/-`). */
function readBlock(src, at) {
  let d = 0;
  let i = at;
  while (i < src.length) {
    if (src.startsWith('/-', i)) { d++; i += 2; }
    else if (src.startsWith('-/', i)) { d--; i += 2; if (d === 0) break; }
    else i++;
  }
  return src.slice(at + 3, i - 2);
}

// ---------------------------------------------------------------------------
// Source access
// ---------------------------------------------------------------------------

/** Cached line reader rooted at a project directory. */
export function sourceReader(projectRoot) {
  const files = new Map();
  const lines = (path) => {
    if (!files.has(path)) {
      // Check the path as written and with symlinks resolved.
      const inside = (root, p) => { const r = relative(root, p); return r && !r.startsWith('..') && !isAbsolute(r); };
      const abs = resolve(projectRoot, path);
      if (!inside(resolve(projectRoot), abs) || !inside(realpathSync(projectRoot), realpathSync(abs))) {
        throw new Error(`source path ${path} is outside the project directory`);
      }
      files.set(path, readFileSync(abs, 'utf-8').split('\n'));
    }
    return files.get(path);
  };
  const scopeCache = new Map();
  const scopes = (path) => {
    if (!scopeCache.has(path)) scopeCache.set(path, sectionScopes(lines(path)));
    return scopeCache.get(path);
  };
  /** `variable`/`include`/`omit` commands in scope where an atom starts. */
  const sectionContext = (atom) => {
    const ct = atom['code-text'];
    if (!ct || !atom['code-path']) return [];
    return scopes(atom['code-path'])(ct['lines-start']);
  };
  const slice = (atom) => {
    const ct = atom['code-text'];
    if (!ct || !atom['code-path']) return null;
    return lines(atom['code-path']).slice(ct['lines-start'] - 1, ct['lines-end']).join('\n');
  };
  return { lines, slice, sectionContext };
}

// ---------------------------------------------------------------------------
// Closure
// ---------------------------------------------------------------------------

/**
 * Does a declaration name match a stop-at entry? An entry matches the name
 * itself and everything under it as a namespace prefix (`Foo` matches `Foo`
 * and `Foo.bar`, not `Foobar`).
 */
export function matchesStopAt(name, stopAt) {
  for (const s of stopAt) {
    const p = s.endsWith('.') ? s.slice(0, -1) : s;
    if (name === p || name.startsWith(p + '.')) return true;
  }
  return false;
}

/** A structure field stands for its whole structure; any other name for itself. */
function canonical(atoms, n) {
  if (atoms[n]?.kind !== 'projection') return n;
  const parent = n.slice(0, n.lastIndexOf('.'));
  return STRUCT_KINDS.has(atoms[parent]?.kind) ? parent : n;
}

/**
 * Walk the dependency graph from a theorem's type.
 *
 * @returns {{ depth: Map<string, number>, stubs: Set<string>, skippedTheorems: Set<string>, missing: Set<string>, beyondMaxDepth: Set<string> }}
 */
export function walk(atoms, rootKey, { maxDepth = 0, stopAt = [] } = {}) {
  const depth = new Map();
  const stubs = new Set();
  const skippedTheorems = new Set();
  const missing = new Set();
  const frontier = new Set();
  const queue = typeDeps(atoms[rootKey]).map((d) => [d, 1]);
  for (let qi = 0; qi < queue.length; qi++) {
    const [d0, dp] = queue[qi];
    if (stopAt.length && atoms[d0] && matchesStopAt(cleanName(d0, atoms[d0]), stopAt)) { stubs.add(d0); continue; }
    const n = canonical(atoms, d0);
    const at = atoms[n];
    if (n === rootKey || depth.has(n) || stubs.has(n)) continue;
    if (!at) { missing.add(n); continue; }
    if (SKIP_KINDS.has(at.kind)) { skippedTheorems.add(n); continue; }
    if (stopAt.length && matchesStopAt(cleanName(n, at), stopAt)) { stubs.add(n); continue; }
    depth.set(n, dp);
    const deps = [...typeDeps(at), ...termDeps(at)];
    if (maxDepth && dp >= maxDepth) { for (const d of deps) frontier.add(canonical(atoms, d)); continue; }
    for (const d of deps) {
      if (!depth.has(d)) queue.push([d, dp + 1]);
    }
  }
  // Declarations that only --max-depth kept out.
  const beyondMaxDepth = new Set([...frontier].filter((n) =>
    n !== rootKey && atoms[n] && !SKIP_KINDS.has(atoms[n].kind) && !depth.has(n) && !stubs.has(n)));
  return { depth, stubs, skippedTheorems, missing, beyondMaxDepth };
}

/**
 * Pick one declaration per emitted source range: nested ranges are dropped,
 * and of several declarations with the same range a non-generated one wins.
 */
function emitUnits(atoms, names) {
  const ranged = [];
  for (const n of names) {
    const at = atoms[n];
    const ct = at['code-text'];
    if (!ct || !at['code-path']) continue;
    ranged.push({ n, path: at['code-path'], s: ct['lines-start'], e: ct['lines-end'], gen: isGenerated(at) });
  }
  // Sort by file, start ascending, end descending: an enclosing range comes first.
  ranged.sort((a, b) => (a.path < b.path ? -1 : a.path > b.path ? 1 : a.s - b.s || b.e - a.e || a.gen - b.gen));
  const units = [];
  let cur = null; // the current outermost range
  for (const r of ranged) {
    if (cur && r.path === cur.path && r.s >= cur.s && r.e <= cur.e) continue; // nested or same range
    units.push(r.n);
    cur = r;
  }
  return units;
}

/** Dependency-first order (iterative DFS, stable by source position). */
function topoOrder(atoms, units) {
  const set = new Set(units);
  const seen = new Set();
  const out = [];
  for (const start of units) {
    if (seen.has(start)) continue;
    const frame = (n) => ({ n, deps: [...typeDeps(atoms[n]), ...termDeps(atoms[n])].map((d) => canonical(atoms, d)), i: 0 });
    const stack = [frame(start)];
    seen.add(start);
    while (stack.length) {
      const top = stack[stack.length - 1];
      let pushed = false;
      while (top.i < top.deps.length) {
        const d = top.deps[top.i++];
        if (set.has(d) && !seen.has(d)) { seen.add(d); stack.push(frame(d)); pushed = true; break; }
      }
      if (!pushed) { stack.pop(); out.push(top.n); }
    }
  }
  return out;
}

/**
 * Build the artifact text for one theorem: its context definitions, then the
 * theorem statement without proof.
 *
 * @param {{ atoms: Record<string, object> }} probe - from loadProbe
 * @param {string} projectRoot - the Lake project the probe was extracted from
 * @param {string} rootKey - atom key of the theorem (see resolveTheorem)
 * @param {{ budget?: number, maxDepth?: number, stopAt?: string[], reader?: object }} [opts]
 *   budget: max characters of definition text (0 = unlimited; the `-- name`
 *   header lines, stubs and the truncation note are not counted); maxDepth: 0 = unlimited;
 *   stopAt: reviewed declaration names or namespace prefixes, shown as
 *   `-- reviewed: <name>` stubs and not expanded.
 */
export function buildContext(probe, projectRoot, rootKey, opts = {}) {
  const { budget = 0, maxDepth = 0, stopAt = [] } = opts;
  const atoms = probe.atoms;
  const root = atoms[rootKey];
  if (!root) throw new Error(`unknown atom ${rootKey}`);
  const reader = opts.reader ?? sourceReader(projectRoot);
  const commandsOf = (atom) => (reader.sectionContext ? reader.sectionContext(atom) : []);
  const sectionOf = (atom) => commandsOf(atom).join('\n');
  // Each declaration's reconstructed commands get their own `section … end`, so
  // they cannot leak into the declarations shown after it.
  const wrap = (section, text) => (section ? `section\n${section}\n${text}\nend` : text);

  const rootRaw = reader.slice(root);
  const statement = rootRaw == null ? '' : stripProof(stripComments(rootRaw));
  if (!statement.trim()) {
    throw new Error(`${cleanName(rootKey, root)} has no source text in the probe file (code-text/code-path missing or empty)`);
  }

  const { depth, stubs, skippedTheorems, missing, beyondMaxDepth } = walk(atoms, rootKey, { maxDepth, stopAt });
  const units = emitUnits(atoms, [...depth.keys()]);
  const ordered = topoOrder(atoms, units);

  const pieces = ordered.map((n) => {
    const text = stripDecreasing(stripComments(reader.slice(atoms[n])));
    const name = cleanName(n, atoms[n]);
    const body = wrap(sectionOf(atoms[n]), text);
    return {
      name, depth: depth.get(n),
      // the budget counts definition text (with its section wrapper), not the `-- name` header lines
      chars: body.length,
      text: body,
    };
  });

  const dropped = [];
  if (budget > 0) {
    let total = pieces.reduce((s, p) => s + p.chars, 0);
    const byDepth = [...pieces].sort((a, b) => b.depth - a.depth || b.chars - a.chars);
    for (const p of byDepth) {
      if (total <= budget) break;
      total -= p.chars;
      p.dropped = true;
      dropped.push(p.name);
    }
  }

  const blocks = [];
  const stubNames = [...stubs].map((n) => cleanName(n, atoms[n])).sort();
  if (stubNames.length) blocks.push(stubNames.map((s) => `-- reviewed: ${s}`).join('\n'));
  for (const p of pieces) {
    if (p.dropped) continue;
    blocks.push(`-- ${p.name}\n${p.text}`);
  }
  const cut = [...beyondMaxDepth].map((n) => cleanName(n, atoms[n])).sort();
  const note = (names, why) => {
    const shown = names.slice(0, 40).join(', ') + (names.length > 40 ? `, ... and ${names.length - 40} more` : '');
    blocks.push(`-- (${names.length} further definitions not shown, ${why}: ${shown})`);
  };
  if (dropped.length) note(dropped, 'over the context budget');
  if (cut.length) note(cut, 'beyond the maximum depth');
  const context = blocks.join('\n\n');

  // The theorem's binders may come from `variable` commands (and `include`) in
  // scope; show those commands, or a conditional statement reads as unconditional.
  const rootSection = sectionOf(root);
  const theoremHeader = rootSection
    ? '-- the theorem, with the variable/include/omit commands in scope at its declaration\n'
    : (context ? '-- the theorem\n' : '');
  const code = (context ? `-- context definitions\n${context}\n\n` : '') + theoremHeader + wrap(rootSection, statement);

  return {
    theorem: cleanName(rootKey, root),
    key: rootKey,
    codePath: root['code-path'],
    line: root['code-text']?.['lines-start'] ?? null,
    code,
    statement,
    section: commandsOf(root),
    contextChars: context.length,
    truncated: dropped,
    beyondMaxDepth: cut,
    stubs: stubNames,
    units: pieces.filter((p) => !p.dropped).map((p) => p.name),
    skippedTheorems: [...skippedTheorems].map((n) => cleanName(n, atoms[n])).sort(),
    external: [...missing].map((n) => n.replace(/^probe:/, '')).sort(),
  };
}
