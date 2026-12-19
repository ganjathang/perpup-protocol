// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {test} from 'node:test';
import {encodeBase58} from '../../client/lib/solana.mjs';
import {exportReopen} from './export-antt.mjs';

const source = name => JSON.parse(readFileSync(new URL(`../fixtures/curve-first-1/launch.reopen.${name}.json`, import.meta.url), 'utf8'));
const literal = name => readFileSync(new URL(`../antt/${name}.antt`, import.meta.url), 'utf8');

for (const [fixture, module, status] of [
  ['success-at-600-seconds', 'ReopenSuccess', 'succeeded result ≡ true'],
  ['too-early-refused', 'ReopenRefusal', 'result ≡ err 909'],
]) {
  test(`exports exact pre- and post-state literals for ${fixture}`, () => {
    const f = source(fixture);
    const text = exportReopen(f);
    assert.equal(text, literal(module));
    assert.match(text.split('\n')[3], /^-- Checker evidence and scope:/);
    assert.ok(text.includes(`ixd = [ 5 ]; slot = ${f.runtime.clock.slot};`));
    assert.ok(text.includes('accs = [ curveKey ]; signers = []; writable = [ curveKey ]'));
    assert.ok(text.includes(`unixTimestamp = ${f.runtime.clock.unixTimestamp}`));
    assert.ok(text.includes('result = reopen ix unixTimestamp charged'));
    assert.ok(text.includes(`pub fx-status : ${status}\nunfolding K\nfx-status = refl`));
    const fromNat = n => encodeBase58(Buffer.from(BigInt(n).toString(16).padStart(64, '0'), 'hex').reverse());
    const [ix] = f.transaction.instructions;
    for (const [field, address] of [
      ['curveKey', ix.accounts[0].pubkey], ['payerKey', f.transaction.feePayer], ['prog', ix.programId],
    ]) {
      assert.equal(fromNat(text.match(new RegExp(`${field} = (\\d+)`))[1]), address);
    }
    for (const [suffix, address] of [['Curve', ix.accounts[0].pubkey], ['Payer', f.transaction.feePayer]]) {
      const pre = f.accounts.find(a => a.address === address);
      const post = f.expect.accounts.find(a => a.address === address) ?? pre;
      for (const [label, expected] of [[`pre${suffix}`, pre], [`expected${suffix}`, post]]) {
        const [, lamports, owner, executable, data] = text.match(new RegExp(
          `${label} = record \\{ lamports = (\\d+); owner = (\\d+); executable = (true|false); bytes = \\[([^\\]]*)\\] \\}`));
        const values = data.trim() ? data.split(',').map(Number) : [];
        assert.equal(Buffer.from(values).toString('base64'), expected.data);
        assert.equal(lamports, expected.lamports);
        assert.equal(fromNat(owner), expected.owner);
        assert.equal(executable, String(expected.executable));
      }
    }
  });
}

test('rejects fixtures outside the model scope and checks the signed clock projection', () => {
  const f = source('success-at-600-seconds');
  const wrapped = {...f, runtime: {...f.runtime, clock: {...f.runtime.clock, unixTimestamp: '-1'}}};
  assert.ok(exportReopen(wrapped).includes('unixTimestamp = 18446744073709551615'));
  f.transaction.instructions[0].data = 'AA==';
  assert.throws(() => exportReopen(f), /expected one legacy Launch Reopen/);
  const masked = source('allowed-at-exactly-frozen-at-plus-600');
  assert.throws(() => exportReopen(masked), /partially asserted/);
});

test('encodes custom error zero using the Solana ProgramError convention', () => {
  const f = source('too-early-refused');
  f.expect.error.code = 0;
  assert.ok(exportReopen(f).includes('fx-status : result ≡ err 4294967296'));
});
