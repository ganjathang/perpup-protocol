// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * Compute-unit measurements and their comparison between two upstream pins.
 *
 * Sources: the `PERPUP_*` measurement lines the PerpUp LiteSVM tests print, the migration sizing JSONL, and the
 * `... CU` figures upstream's own suite prints. Every figure becomes `key -> compute units`; a comparison flags every
 * increase and fails when one exceeds the tolerance or when a required key is missing on either side.
 */

/** Costs the owner asked to compare, as keys of `parseMeasurements`. A missing one is a failure, never a pass. */
export const REQUIRED_COSTS = Object.freeze([
  'launch:graduate:v0',
  'launch:aggregateAndGraduate:v0',
  'launch:claimFlat:legacy',
  'launch:claimWithPositionAndFees:legacy',
  'launch:publishTwoObservationsAndAggregate:legacy',
  'feed:observeCreate',
  'feed:observeUpdate',
  'feed:aggregateCreate',
  'splitter:SPLIT',
]);

const TAGS = {PERPUP_LAUNCH: 'launch', PERPUP_FEED: 'feed', PERPUP_FEE_SPLITTER: 'splitter'};
const LINE = /^(PERPUP_(?:LAUNCH|FEED|FEE_SPLITTER)(?:_[A-Z_]+)?) (\{.*\})\s*$/;

function put(map, key, cu) {
  let k = key;
  for (let n = 2; map.has(k); n += 1) k = `${key}#${n}`;
  map.set(k, cu);
}

/** `Map key -> cu` from log text with `PERPUP_*` lines and from sizing records (`{variant, format, cu}` objects). */
export function parseMeasurements(logText, sizingRecords = []) {
  const out = new Map();
  for (const line of logText.split('\n')) {
    const text = line.trim().replace(/^.*?(?=PERPUP_)/, '');
    if (!/^PERPUP_(?:LAUNCH|FEED|FEE_SPLITTER)(?:_[A-Z_]+)?\b/.test(text)) continue;
    const m = LINE.exec(text);
    if (!m) throw new Error(`measurement line is not a tag followed by a JSON object: ${text.slice(0, 120)}`);
    const body = JSON.parse(m[2]);
    const [, tag] = /^(PERPUP_(?:LAUNCH|FEED|FEE_SPLITTER))/.exec(m[1]);
    const suffix = m[1].slice(tag.length).replace(/^_/, '');
    if (!Number.isFinite(body.cu)) continue;
    const name = body.instruction ?? (suffix || 'SPLIT');
    put(out, `${TAGS[tag]}:${name}${body.format ? `:${body.format}` : ''}`, body.cu);
  }
  for (const r of sizingRecords) if (Number.isFinite(r.cu)) put(out, `sizing:${r.variant}:${r.format}`, r.cu);
  return out;
}

const GROUP = /((?:\d[\d,_]*\s*\/\s*)*\d[\d,_]*)\s*CU\b/g;
/** `Map key -> cu` from the output of upstream's `svm-runner` suite: every `<n> CU` or `<a> / <b> CU` figure of a line. */
export function parseSuiteCosts(text) {
  const out = new Map();
  let suite = 'pre';
  for (const line of text.split('\n')) {
    const s = /\[PASS\] Suite (\w+)/.exec(line);
    if (s) suite = s[1];
    if (!/\bCU\b/.test(line)) continue;
    const label = line.replace(/\d[\d,_.]*/g, '#').replace(/\s+/g, ' ').trim().slice(0, 90);
    let group = 0;
    for (const m of line.matchAll(GROUP)) {
      m[1].split('/').map(x => Number(x.replace(/[,_\s]/g, ''))).forEach((cu, i) => put(out, `suite:${suite}:${label}:${group}.${i}`, cu));
      group += 1;
    }
  }
  return out;
}

/** Sources whose figures all must exist on both sides: the families of the PerpUp tests, the splitter and the sizing. */
export const STRICT_FAMILIES = Object.freeze(['launch', 'feed', 'splitter', 'sizing']);
const familyOf = key => key.slice(0, key.indexOf(':'));
const suiteOf = key => /^suite:([^:]+):/.exec(key)?.[1] ?? null;

function statusOf(base, cand, tolerancePct) {
  if (base === null) return 'new';
  if (cand === null) return 'missing';
  if (cand === base) return 'same';
  if (cand < base) return 'decrease';
  return (cand - base) * 100 <= base * tolerancePct ? 'increase-within-tolerance' : 'increase';
}

const rowOf = (key, base, cand, tolerancePct, renamedTo = null) => ({key, ...(renamedTo ? {renamedTo} : {}), baseline: base, candidate: cand,
  delta: base === null || cand === null ? null : cand - base, percent: base === null || cand === null || base === 0 ? null : Math.round((cand - base) * 10000 / base) / 100,
  status: statusOf(base, cand, tolerancePct)});

/**
 * Upstream's suite keys its figures by printed label. A figure whose label changed is paired with a candidate figure of the
 * same suite that has no counterpart, in order, and compared like any other (`renamedTo`); a baseline figure that stays
 * unpaired is `missing`. Returns the rows.
 */
function pairRenamedSuiteRows(rows, tolerancePct) {
  const missing = rows.filter(r => r.status === 'missing' && familyOf(r.key) === 'suite');
  const added = rows.filter(r => r.status === 'new' && familyOf(r.key) === 'suite');
  const paired = new Set();
  for (const m of missing) {
    const match = added.find(a => !paired.has(a) && suiteOf(a.key) === suiteOf(m.key));
    if (!match) continue;
    paired.add(match);
    paired.add(m);
  }
  const out = rows.filter(r => !paired.has(r));
  const used = new Set();
  for (const m of missing) {
    if (!paired.has(m)) continue;
    const match = added.find(a => paired.has(a) && !used.has(a) && suiteOf(a.key) === suiteOf(m.key));
    used.add(match);
    out.push(rowOf(m.key, m.baseline, match.candidate, tolerancePct, match.key));
  }
  return out.sort((a, b) => a.key.localeCompare(b.key));
}

/**
 * Compares candidate with baseline. Row status: `same`, `decrease`, `increase-within-tolerance` (still flagged),
 * `increase` (over the tolerance, fails), `new` (only in the candidate), `missing` (only in the baseline). Fails on an
 * increase over the tolerance, a required key absent on either side, any baseline figure with no counterpart (after
 * pairing renamed suite figures), and a source with no figure at all on either side.
 */
export function compareCosts(baseline, candidate, {tolerancePct = 1, required = REQUIRED_COSTS} = {}) {
  const raw = [...new Set([...baseline.keys(), ...candidate.keys()])].sort().map(key => rowOf(key, baseline.get(key) ?? null, candidate.get(key) ?? null, tolerancePct));
  const rows = pairRenamedSuiteRows(raw, tolerancePct);
  const missingRequired = required.filter(k => !baseline.has(k) || !candidate.has(k)).map(k => ({key: k, inBaseline: baseline.has(k), inCandidate: candidate.has(k)}));
  const increases = rows.filter(r => r.status === 'increase' || r.status === 'increase-within-tolerance');
  const vanished = rows.filter(r => r.status === 'missing');
  const missingFamilies = [...STRICT_FAMILIES, 'suite'].flatMap(f => [['baseline', baseline], ['candidate', candidate]]
    .filter(([, m]) => ![...m.keys()].some(k => familyOf(k) === f)).map(([side]) => ({family: f, side})));
  const failures = [...rows.filter(r => r.status === 'increase'), ...vanished];
  return {tolerancePct, rows, increases, missingRequired, missingFamilies, vanished, ok: failures.length === 0 && missingRequired.length === 0 && missingFamilies.length === 0, failures};
}

/** Size comparison of executables `{name -> {size, sha256}}`: `[{name, baseline, candidate, delta, identical}]`. */
export function compareExecutables(baseline, candidate) {
  return [...new Set([...Object.keys(baseline), ...Object.keys(candidate)])].sort().map(name => {
    const b = baseline[name] ?? null;
    const c = candidate[name] ?? null;
    return {name, baselineSize: b?.size ?? null, candidateSize: c?.size ?? null, baselineSha256: b?.sha256 ?? null, candidateSha256: c?.sha256 ?? null,
      deltaSize: b && c ? c.size - b.size : null, identical: Boolean(b && c && b.sha256 === c.sha256)};
  });
}
