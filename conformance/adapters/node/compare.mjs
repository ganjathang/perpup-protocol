// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * A compact JavaScript version of the comparison the runner applies to an outcome (conformance/ADAPTERS.md, "How
 * an outcome is judged"), for adapter authors who want to check an adapter without Rust. The runner is the
 * authority; this file implements the same rules in under sixty lines.
 */
const stateOf = a => (a && a.exists !== false ? {exists: true, lamports: a.lamports, owner: a.owner, executable: a.executable, data: a.data} : {exists: false});

const same = (want, got, ignore = []) => {
  if (want.exists !== got.exists) return false;
  if (!want.exists) return true;
  if (want.lamports !== got.lamports || want.owner !== got.owner || want.executable !== got.executable) return false;
  const a = Buffer.from(want.data, 'base64');
  const b = Buffer.from(got.data, 'base64');
  if (a.length !== b.length) return false;
  for (const r of ignore) { a.fill(0, r.offset, r.offset + r.length); b.fill(0, r.offset, r.offset + r.length); }
  return a.equals(b);
};

/** The list of differences between the fixture's expectation and an outcome; empty means conformant. */
export function judge(fixture, outcome) {
  const diffs = [];
  const {expect} = fixture;
  if (outcome.status !== expect.status) diffs.push(`status: expected ${expect.status}, actual ${outcome.status}`);
  if (expect.status === 'failure') {
    const sameError = ['scope', 'instructionIndex', 'type', 'code'].every(k => expect.error?.[k] === outcome.error?.[k]);
    if (!sameError) diffs.push(`error: expected ${JSON.stringify(expect.error)}, actual ${JSON.stringify(outcome.error)}`);
  } else if (outcome.error) diffs.push(`error: none expected, actual ${JSON.stringify(outcome.error)}`);
  const reported = new Map((outcome.accounts ?? []).map(a => [a.address, a]));
  const pre = new Map(fixture.accounts.map(a => [a.address, stateOf(a)]));
  // An account the outcome does not report is unchanged.
  const actual = address => (reported.has(address) ? stateOf(reported.get(address)) : pre.get(address) ?? {exists: false});
  for (const want of expect.accounts) if (!same(stateOf(want), actual(want.address), want.ignore)) diffs.push(`${want.address}: differs from the expected state`);
  for (const address of expect.unchanged) if (!same(pre.get(address) ?? {exists: false}, actual(address))) diffs.push(`${address}: changed although it must be unchanged`);
  const listed = new Set([...expect.accounts.map(a => a.address), ...expect.unchanged]);
  for (const address of reported.keys()) if (!listed.has(address) && !same(pre.get(address) ?? {exists: false}, actual(address))) diffs.push(`${address}: changed but not covered by the fixture`);
  let from = 0;
  for (const marker of expect.logMarkers ?? []) {
    const at = (outcome.logs ?? []).slice(from).findIndex(l => l.includes(marker));
    if (at < 0) diffs.push(`log marker not found in order: ${marker}`);
    else from += at + 1;
  }
  return diffs;
}
