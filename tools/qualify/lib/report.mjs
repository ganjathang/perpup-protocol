// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * The qualification report: its schema, the verdict, and the summary table.
 *
 * A commit is `qualified` only when every required step is present, has the status `passed`, and carries evidence.
 * A step that did not run, was blocked, or passed without evidence is never a pass, so a skipped or cached-away step
 * cannot qualify a commit.
 */

export const SCHEMA_VERSION = 1;

/** The steps a qualification must pass, in run order, with the lettered item of the owner's brief they implement. */
export const REQUIRED_STEPS = Object.freeze([
  {id: 'fetch', item: 'a', title: 'Fetch upstream at the commit, verify the clean checkout'},
  {id: 'manifest', item: 'a', title: 'Toolchain and package manifest against the previous pin'},
  {id: 'upstream-proofs', item: 'b', title: "Upstream's own full check and proof replay"},
  {id: 'certify', item: 'c', title: 'Core, Vault, OracleAmmMatcher, OracleAdapter certified and compared with the index'},
  {id: 'abi', item: 'd', title: 'ABI drift of everything PerpUp calls or reads'},
  {id: 'perpup-build', item: 'e', title: 'PerpUp programs rebuilt and certified with the candidate compiler'},
  {id: 'perpup-tests', item: 'e', title: "PerpUp's LiteSVM tests and upstream's cargo test suite"},
  {id: 'upstream-suite', item: 'e', title: "Upstream's svm-runner suite against the candidate executables"},
  {id: 'costs', item: 'f', title: 'Compute units against the previous pin'},
  {id: 'released-generation', item: '-', title: 'Files of the released generation unchanged by the run'},
]);

export const STATUSES = Object.freeze(['passed', 'failed', 'blocked', 'skipped']);
const HEX40 = /^[0-9a-f]{40}$/;
const HEX64 = /^[0-9a-f]{64}$/;

/** Schema errors of a step record (empty list when valid). `passed` requires evidence and a duration. */
export function stepErrors(step) {
  const errors = [];
  if (typeof step?.id !== 'string' || step.id === '') return ['step has no id'];
  const at = `step ${step.id}`;
  if (!STATUSES.includes(step.status)) errors.push(`${at}: status ${JSON.stringify(step.status)} is not one of ${STATUSES.join(', ')}`);
  if (typeof step.durationSeconds !== 'number' || !(step.durationSeconds >= 0)) errors.push(`${at}: durationSeconds missing`);
  if (!Array.isArray(step.evidence)) errors.push(`${at}: evidence is not a list`);
  else for (const e of step.evidence) if (typeof e?.path !== 'string' || !HEX64.test(e.sha256 ?? '')) errors.push(`${at}: evidence entry without path and SHA-256`);
  if (step.status === 'passed' && Array.isArray(step.evidence) && step.evidence.length === 0) errors.push(`${at}: passed without evidence`);
  if (step.status !== 'passed' && typeof step.error !== 'string') errors.push(`${at}: ${step.status} without an error text`);
  if (step.status === 'passed' && step.cached !== undefined && typeof step.cached !== 'boolean') errors.push(`${at}: cached is not a boolean`);
  return errors;
}

/**
 * The verdict of a list of step records: `{qualified, failingStep, reason, errors}`. `failingStep` is the first
 * required step (in run order) that is missing or not `passed`. Records with schema errors disqualify.
 */
export function verdictOf(steps) {
  const errors = steps.flatMap(stepErrors);
  const byId = new Map(steps.map(s => [s.id, s]));
  for (const {id} of REQUIRED_STEPS) {
    const s = byId.get(id);
    if (!s) return {qualified: false, failingStep: id, reason: `step ${id} did not run`, errors};
    if (s.status !== 'passed') return {qualified: false, failingStep: id, reason: s.error ?? `step ${id} is ${s.status}`, errors};
  }
  if (errors.length > 0) return {qualified: false, failingStep: null, reason: 'the report has schema errors', errors};
  return {qualified: true, failingStep: null, reason: null, errors};
}

/** Errors of a whole report document (empty list when valid). */
export function reportErrors(report) {
  const errors = [];
  if (report?.schemaVersion !== SCHEMA_VERSION) errors.push(`schemaVersion is not ${SCHEMA_VERSION}`);
  if (!HEX40.test(report?.candidate?.commit ?? '')) errors.push('candidate.commit is not a 40-hex commit');
  if (!HEX40.test(report?.baseline?.commit ?? '')) errors.push('baseline.commit is not a 40-hex commit');
  if (!Array.isArray(report?.steps)) return [...errors, 'steps is not a list'];
  errors.push(...report.steps.flatMap(stepErrors));
  const expected = verdictOf(report.steps);
  if (report.verdict?.qualified !== expected.qualified) errors.push(`verdict.qualified ${report.verdict?.qualified} contradicts the steps (${expected.qualified})`);
  if ((report.verdict?.failingStep ?? null) !== expected.failingStep) errors.push(`verdict.failingStep ${report.verdict?.failingStep} contradicts the steps (${expected.failingStep})`);
  return errors;
}

/** Plain-text summary table: one row per required step, then the verdict. */
export function summaryTable(report) {
  const byId = new Map(report.steps.map(s => [s.id, s]));
  const rows = REQUIRED_STEPS.map(({id, item, title}) => {
    const s = byId.get(id);
    return [item, id, s ? s.status + (s.cached ? ' (cached)' : '') : 'not run', s ? `${s.durationSeconds}s` : '-', title];
  });
  const widths = [0, 1, 2, 3].map(i => Math.max(...rows.map(r => String(r[i]).length), ['item', 'step', 'status', 'time'][i].length));
  const line = r => `${String(r[0]).padEnd(widths[0])}  ${String(r[1]).padEnd(widths[1])}  ${String(r[2]).padEnd(widths[2])}  ${String(r[3]).padStart(widths[3])}  ${r[4]}`;
  const v = report.verdict;
  return [line(['item', 'step', 'status', 'time', 'description']), ...rows.map(line), '',
    `upstream ${report.candidate.commit} against ${report.baseline.commit}: ${v.qualified ? 'QUALIFIED' : `NOT QUALIFIED at step ${v.failingStep ?? '-'}: ${v.reason}`}`].join('\n');
}

/** Candidate pins and everything the next generation needs when the commit is qualified. */
export const pinsOf = report => ({percolatorLean: report.candidate.commit, leanSvm: report.candidate.leanSvm, toolchain: report.candidate.toolchain});
