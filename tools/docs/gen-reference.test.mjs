// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {test} from 'node:test';
import {MEANINGS, OUTPUTS, PROGRAMS, parseCreated, parseEntryPoints, parseErrors, parseTags} from './gen-reference.mjs';

test('docs/ERRORS.md and docs/ACCOUNTS.md match the Lean sources', () => {
  for (const [path, render] of Object.entries(OUTPUTS)) {
    assert.equal(readFileSync(new URL(`../../${path}`, import.meta.url), 'utf8'), render(), `${path}: run node tools/docs/gen-reference.mjs`);
  }
});

test('parsers read the source forms they document', () => {
  assert.deepEqual(parseErrors('abbrev dust           : UInt64 := 911  -- zero payout\n  def x : UInt64 := 5\n'), [{code: 911, name: 'dust', note: 'zero payout'}]);
  assert.deepEqual(parseEntryPoints('/-- Op 5 Reopen: 1 account, 1 byte. -/'), [{op: 5, name: 'Reopen', accounts: 1, bytes: 1}]);
  assert.deepEqual(parseTags('abbrev TAG_CURVE : UInt32 := 0x76727563     -- "curv"\n'), [{name: 'TAG_CURVE', ascii: 'curv', note: ''}]);
  assert.deepEqual(parseCreated('  createPda payer market sysProg rent (AccountView.keyPtr core) SIZE_MARKET TAG_MARKET curveKey bMarket\n'),
    [{account: 'market', owner: 'core', size: 'SIZE_MARKET', tag: 'TAG_MARKET', key: 'curveKey'}]);
});

test('every Launch error code is documented once', () => {
  const text = readFileSync(new URL('../../docs/ERRORS.md', import.meta.url), 'utf8');
  for (const code of [900, 901, 902, 903, 904, 905, 906, 907, 908, 909, 910, 911, 800, 809, 1000, 1015]) {
    assert.equal(text.match(new RegExp(`^\\| ${code} \\|`, 'gm'))?.length, 1, String(code));
  }
});

test('every error has a meaning or a source comment, and every meaning names a real error', async () => {
  const {readFileSync: read} = await import('node:fs');
  for (const p of PROGRAMS) {
    const text = read(new URL(`../../${p.path}`, import.meta.url), 'utf8');
    const section = text.slice(text.indexOf(p.errors[0]), text.indexOf(p.errors[1], text.indexOf(p.errors[0]) + 1));
    const errors = parseErrors(section);
    assert.ok(errors.length >= 10, p.name);
    for (const e of errors) assert.ok(MEANINGS[p.name]?.[e.name] || e.note, `${p.name} ${e.name} has no meaning`);
    for (const name of Object.keys(MEANINGS[p.name] ?? {})) assert.ok(errors.some(e => e.name === name), `${p.name} ${name} is not an error`);
  }
});
