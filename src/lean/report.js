/**
 * Reports for `claimcheck lean`: a Markdown table for GitHub step summaries
 * or PR comments, and a JSON document.
 */

/** Escape a value for a Markdown table cell (one line, no pipes). */
export function cell(v) {
  return String(v ?? '')
    .replace(/\r?\n+/g, ' ')
    .replace(/\|/g, '\\|')
    .trim();
}

function truncatedLabel(r) {
  const parts = [];
  const budget = r.context?.truncated?.length ?? 0;
  const depth = r.context?.beyondMaxDepth?.length ?? 0;
  if (budget) parts.push(`${budget} over budget`);
  if (depth) parts.push(`${depth} beyond max depth`);
  return parts.length ? `yes (${parts.join(', ')})` : 'no';
}

function clip(s, max) {
  const t = String(s ?? '');
  return t.length > max ? t.slice(0, max - 1) + '…' : t;
}

/**
 * Render a report as Markdown: a summary line, one table row per theorem, and
 * a details block for each disputed theorem.
 *
 * @param {{ domain: string, summary: object, results: object[] }} report - as written by `--json`
 * @returns {string}
 */
export function renderMarkdown(report) {
  const { summary, results } = report;
  const lines = [];
  lines.push(`## claimcheck (Lean): ${report.domain}`);
  lines.push('');
  const parts = [`**${summary.confirmed}** confirmed`, `**${summary.disputed}** disputed`];
  if (summary.error) parts.push(`**${summary.error}** error${summary.error === 1 ? '' : 's'}`);
  lines.push(`${results.length} theorem${results.length === 1 ? '' : 's'} checked: ${parts.join(', ')}.`);
  lines.push('');
  lines.push('| Theorem | Verdict | Weakening type | Discrepancy | Requirement source | Context truncated? |');
  lines.push('|---|---|---|---|---|---|');
  for (const r of results) {
    const verdict = r.status === 'confirmed' ? 'confirmed' : r.status === 'disputed' ? '**disputed**' : `error`;
    const weak = r.status === 'disputed' && r.weakeningType && r.weakeningType !== 'none' ? r.weakeningType : '';
    const disc = r.status === 'error' ? r.error : r.status === 'disputed' ? r.discrepancy : '';
    lines.push(`| \`${cell(r.theorem)}\` | ${verdict} | ${cell(weak)} | ${cell(clip(disc, 400))} | ${cell(r.requirementSource)} | ${truncatedLabel(r)} |`);
  }
  const disputed = results.filter((r) => r.status === 'disputed');
  if (disputed.length) {
    lines.push('');
    lines.push('### Disputed');
    for (const r of disputed) {
      lines.push('');
      lines.push(`<details><summary><code>${escapeHtml(r.theorem)}</code></summary>`);
      lines.push('');
      lines.push(`**Requirement** (${escapeHtml(r.requirementSource)}): ${escapeHtml(r.requirement)}`);
      lines.push('');
      if (r.informalization?.naturalLanguage) {
        lines.push(`**Back-translation:** ${escapeHtml(r.informalization.naturalLanguage)}`);
        lines.push('');
      }
      if (r.discrepancy) {
        lines.push(`**Discrepancy:** ${escapeHtml(r.discrepancy)}`);
        lines.push('');
      }
      lines.push('</details>');
    }
  }
  lines.push('');
  lines.push('_claimcheck is a triage aid: a disputed verdict is a prompt to read the statement, not proof of a bug, and a confirmed verdict is not a proof of meaning._');
  return lines.join('\n') + '\n';
}

function escapeHtml(s) {
  return String(s ?? '').replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
}

/** Count results by status. */
export function summarize(results) {
  const summary = { confirmed: 0, disputed: 0, error: 0 };
  for (const r of results) summary[r.status === 'confirmed' ? 'confirmed' : r.status === 'disputed' ? 'disputed' : 'error']++;
  return summary;
}
