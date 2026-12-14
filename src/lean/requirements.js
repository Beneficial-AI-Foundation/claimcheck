/**
 * Requirement sources for `claimcheck lean`: a CSV/JSON file of
 * `{theorem, requirement}` pairs, or each theorem's own docstring.
 */
import { readFileSync } from 'node:fs';
import { basename } from 'node:path';

import { cleanName, isGenerated } from './probe.js';
import { docstringAt } from './closure.js';

/**
 * Parse RFC 4180 CSV (quoted fields, doubled quotes, newlines inside quotes).
 *
 * @param {string} text
 * @returns {{ fields: string[], line: number }[]} rows with their 1-based start line
 */
export function parseCsv(text) {
  const rows = [];
  let row = [];
  let field = '';
  let quoted = false;
  let line = 1;
  let rowLine = 1;
  const s = text.replace(/^﻿/, '');
  for (let i = 0; i < s.length; i++) {
    const c = s[i];
    if (quoted) {
      if (c === '"') {
        if (s[i + 1] === '"') { field += '"'; i++; }
        else if (i + 1 < s.length && !',\r\n'.includes(s[i + 1])) throw new Error(`text after a closing quote on line ${line}`);
        else quoted = false;
      } else {
        if (c === '\n') line++;
        field += c;
      }
      continue;
    }
    if (c === '"') {
      if (field !== '') throw new Error(`quote inside an unquoted field on line ${line}`);
      quoted = true;
    }
    else if (c === ',') { row.push(field); field = ''; }
    else if (c === '\n' || c === '\r') {
      if (c === '\r' && s[i + 1] === '\n') i++;
      row.push(field);
      rows.push({ fields: row, line: rowLine });
      row = []; field = '';
      line++;
      rowLine = line;
    } else field += c;
  }
  if (quoted) throw new Error(`unterminated quoted field starting on line ${rowLine}`);
  if (field !== '' || row.length) { row.push(field); rows.push({ fields: row, line: rowLine }); }
  return rows.filter((r) => r.fields.some((f) => f.trim() !== ''));
}

/**
 * Parse a requirements file: CSV with a `theorem,requirement` header (other
 * columns ignored, any order), or a JSON array of `{theorem, requirement}`.
 *
 * @param {string} text
 * @param {string} [name] - file name, used for `source` labels and format detection
 * @returns {{ theorem: string, requirement: string, source: string }[]}
 */
export function parseRequirements(text, name = 'requirements') {
  const label = basename(name);
  const trimmed = text.trimStart();
  if (/\.json$/i.test(name) || trimmed.startsWith('[')) {
    const arr = JSON.parse(text);
    if (!Array.isArray(arr)) throw new Error(`${label}: expected a JSON array of {theorem, requirement}`);
    return arr.map((e, i) => {
      if (!e || typeof e.theorem !== 'string' || typeof e.requirement !== 'string' || !e.theorem.trim() || !e.requirement.trim()) {
        throw new Error(`${label}[${i}]: each entry needs non-empty string fields "theorem" and "requirement"`);
      }
      return { theorem: e.theorem.trim(), requirement: e.requirement.trim(), source: `${label}[${i}]` };
    });
  }
  const rows = parseCsv(text);
  if (rows.length === 0) throw new Error(`${label}: empty`);
  const header = rows[0].fields.map((h) => h.trim().toLowerCase());
  const ti = header.indexOf('theorem');
  const ri = header.indexOf('requirement');
  if (ti < 0 || ri < 0) throw new Error(`${label}: CSV header must contain "theorem" and "requirement" columns`);
  const out = [];
  for (const r of rows.slice(1)) {
    const theorem = (r.fields[ti] ?? '').trim();
    const requirement = (r.fields[ri] ?? '').trim();
    if (!theorem && !requirement) continue;
    if (!theorem || !requirement) throw new Error(`${label}:${r.line}: row needs both a theorem and a requirement`);
    out.push({ theorem, requirement, source: `${label}:${r.line}` });
  }
  return out;
}

/** Read and parse a requirements file (see parseRequirements). */
export function loadRequirements(path) {
  return parseRequirements(readFileSync(path, 'utf-8'), path);
}

/**
 * Glob to RegExp over `/`-separated paths: `**` any number of segments,
 * `*` within a segment, `?` one character, `{a,b}` alternatives.
 */
export function globToRegExp(glob) {
  const convert = (g, top) => {
    let re = '';
    for (let i = 0; i < g.length; i++) {
      const c = g[i];
      if (c === '*') {
        if (g[i + 1] === '*') {
          i++;
          if (g[i + 1] === '/') { i++; re += '(?:.*/)?'; } else re += '.*';
        } else re += '[^/]*';
      } else if (c === '?') re += '[^/]';
      else if (c === '{' && top && g.indexOf('}', i) > i) {
        const j = g.indexOf('}', i);
        re += '(?:' + g.slice(i + 1, j).split(',').map((a) => convert(a, false)).join('|') + ')';
        i = j;
      } else re += c.replace(/[.+^$(){}|[\]\\]/g, '\\$&');
    }
    return re;
  };
  return new RegExp('^' + convert(glob, true) + '$');
}

/** True if `path` matches one of `globs`, or if there are no globs. */
export function matchesAnyGlob(path, globs) {
  if (!globs || globs.length === 0) return true;
  return globs.some((g) => globToRegExp(g).test(path));
}

/**
 * Requirements from docstrings: every theorem that has one, optionally
 * restricted to `include` globs over `code-path`.
 *
 * @param {{ atoms: Record<string, object> }} probe
 * @param {{ lines: (path: string) => string[] }} reader - see sourceReader
 * @param {{ include?: string[] }} [opts]
 * @returns {{ theorem: string, key: string, requirement: string, source: string }[]}
 */
export function docstringRequirements(probe, reader, { include } = {}) {
  const out = [];
  for (const [key, at] of Object.entries(probe.atoms)) {
    if (at.kind !== 'theorem' || isGenerated(at)) continue;
    const ct = at['code-text'];
    const path = at['code-path'];
    if (!ct || !path) continue;
    if (!matchesAnyGlob(path, include)) continue;
    const name = cleanName(key, at);
    const doc = docstringAt(reader.lines(path), ct['lines-start'], ct['lines-end']);
    if (!doc) continue;
    out.push({ theorem: name, key, requirement: doc, source: `docstring ${path}:${ct['lines-start']}`, path, line: ct['lines-start'] });
  }
  out.sort((a, b) => (a.path < b.path ? -1 : a.path > b.path ? 1 : a.line - b.line));
  return out.map(({ path, line, ...r }) => r);
}
