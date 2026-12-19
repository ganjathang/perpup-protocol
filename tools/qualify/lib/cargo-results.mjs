// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * Reads `cargo test` output (including `--nocapture` runs, where a test's own output separates its name from `ok`). A test run counts as having run only when it printed `test result:` lines; a log
 * without any, or with a failed line, is never a pass.
 */

const RESULT = /^test result: (ok|FAILED)\. (\d+) passed; (\d+) failed; (\d+) ignored; (\d+) measured; (\d+) filtered out/;
const TEST_START = /^test (\S+) \.\.\. (.*)$/;

/**
 * `{results, tests, passed, failed, ignored}` from the text of one or more `cargo test` invocations. Each entry of
 * `results` also lists the `passedNames` of the invocation (the tests printed before its `test result:` line); `tests`
 * is every test of every invocation.
 */
export function parseCargoOutput(text) {
  const results = [];
  const tests = [];
  let current = [];
  let pending = null;
  const settle = (name, outcome) => { const t = {name, outcome}; tests.push(t); current.push(t); };
  for (const line of text.split('\n')) {
    const result = RESULT.exec(line);
    if (result) {
      results.push({ok: result[1] === 'ok', passed: Number(result[2]), failed: Number(result[3]), ignored: Number(result[4]), filteredOut: Number(result[6]),
        passedNames: current.filter(t => t.outcome === 'ok').map(t => t.name)});
      current = [];
      pending = null;
      continue;
    }
    const start = TEST_START.exec(line);
    if (start) {
      const outcome = /^(ok|FAILED|ignored)\b/.exec(start[2]);
      if (outcome) { settle(start[1], outcome[1]); pending = null; } else pending = start[1];
    } else if (pending && /^(ok|FAILED)$/.test(line.trim())) { settle(pending, line.trim()); pending = null; }
  }
  return {results, tests, passed: results.reduce((n, r) => n + r.passed, 0), failed: results.reduce((n, r) => n + r.failed, 0),
    ignored: results.reduce((n, r) => n + r.ignored, 0)};
}

/**
 * Judges a candidate run against a baseline run of the same invocations. Returns the list of problems (empty = fine):
 * no result printed; a failed result; an invocation that ran no test (a filter that matched nothing is not a run); a
 * different number of invocations than the baseline; PerpUp tests (`perpup_` in the name) that passed at the baseline
 * and did not pass now; and fewer passed tests than the baseline allows. `allowedLossPct` is the share of passed
 * tests that may disappear (default 0: any loss needs the caller's explicit acknowledgement).
 */
export function judgeTests(candidate, baseline, {allowedLossPct = 0} = {}) {
  const problems = [];
  if (candidate.results.length === 0) return ['no `test result:` line was printed: the tests did not run'];
  if (candidate.passed === 0) problems.push('no test passed');
  if (candidate.failed > 0 || candidate.results.some(r => !r.ok)) {
    const failed = candidate.tests.filter(t => t.outcome === 'FAILED').map(t => t.name);
    problems.push(`${candidate.failed} test(s) failed${failed.length ? `: ${failed.slice(0, 10).join(', ')}` : ''}`);
  }
  if (baseline) {
    if (candidate.results.length !== baseline.results.length) problems.push(`${candidate.results.length} test invocations printed results, ${baseline.results.length} at the previous pin`);
    else candidate.results.forEach((r, i) => { if (r.passed === 0 && baseline.results[i].passed > 0) problems.push(`invocation ${i + 1} ran no test (${baseline.results[i].passed} at the previous pin)`); });
    const ranBefore = new Set(baseline.tests.filter(t => t.outcome === 'ok').map(t => t.name));
    const passedNow = new Set(candidate.tests.filter(t => t.outcome === 'ok').map(t => t.name));
    const lostPerpUp = [...ranBefore].filter(n => n.includes('perpup_') && !passedNow.has(n));
    if (lostPerpUp.length > 0) problems.push(`PerpUp tests that passed at the previous pin did not pass: ${lostPerpUp.slice(0, 10).join(', ')}`);
    const lost = candidate.results.length === baseline.results.length
      ? baseline.results.flatMap((b, i) => { const now = new Set(candidate.results[i].passedNames ?? []); return (b.passedNames ?? []).filter(n => !now.has(n)).map(n => `${i + 1}:${n}`); })
      : [...ranBefore].filter(n => !passedNow.has(n));
    if (lost.length > Math.floor(baseline.passed * allowedLossPct / 100)) {
      problems.push(`${lost.length} test(s) that passed at the previous pin did not pass or run, per invocation${allowedLossPct > 0 ? ` (more than ${allowedLossPct}% of ${baseline.passed})` : ''}: ${lost.slice(0, 8).join(', ')}`);
    }
    if (baseline.passed > 0 && candidate.passed < baseline.passed * (1 - allowedLossPct / 100)) {
      problems.push(`${candidate.passed} tests passed against ${baseline.passed} at the previous pin${allowedLossPct > 0 ? ` (more than ${allowedLossPct}% fewer)` : ''}`);
    }
  } else if (candidate.results.some(r => r.passed === 0)) problems.push('an invocation ran no test');
  return problems;
}
