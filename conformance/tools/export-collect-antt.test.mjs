// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {test} from 'node:test';
import {encodeBase58} from '../../client/lib/solana.mjs';
import {collectVectors} from './g0001-collect.mjs';
import {checkCollectProjection, exportCollectSuite} from './export-collect-antt.mjs';

const program = '5jKh25biPsnrmLWXXuqKNH2Q67j69T4Q7Zew5c8wJKaV';
const quote = '4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU';
const fixtures = collectVectors(program, quote, '0'.repeat(64));
const output = readFileSync(new URL('../antt/CollectFixtures.antt', import.meta.url), 'utf8');

function decodeKey(n) {
  return encodeBase58(Buffer.from(BigInt(n).toString(16).padStart(64, '0'), 'hex').reverse());
}

const decodeList = (value) => value.trim() ? value.split(',').map((x) => x.trim()) : [];

function readAccounts(text) {
  return new Map(Array.from(text.matchAll(
    /^(account-\d+) = record \{ lamports = (\d+); owner = (\d+); executable = (true|false); bytes = \[([^\]]*)\] \}/gm,
  ), ([, label, lamports, owner, executable, data]) => [label, {
    lamports, owner: decodeKey(owner), executable: executable === 'true',
    data: Buffer.from(decodeList(data).map(Number)).toString('base64'),
  }]));
}

function accountFields({lamports, owner, executable, data}) {
  return {lamports, owner, executable, data};
}

test('reproduces the AnTT literals with either source fixture order', () => {
  assert.equal(exportCollectSuite(fixtures), output);
  assert.equal(exportCollectSuite([...fixtures].reverse()), output);
  assert.match(output.split('\n')[3], /Checker evidence and scope/);
  assert.match(output, /svm\.Spl\.transferChecked/);
  assert.equal((output.match(/upd \(λ k\. empty\)/g) ?? []).length, 8);
  assert.doesNotMatch(output, /upd \(empty\)/);
});

test('projected settlement effects match all eight independent byte fixtures', () => {
  const projection = Object.fromEntries(fixtures.map((f) => {
    const {due, error} = checkCollectProjection(f);
    return [f.name.split('.').at(-1), error ?? due];
  }));
  assert.deepEqual(projection, {
    'rounded-zero': 0n, carry: 2n, last: 1n, wide: 3n,
    'already-paid': 930, owner: 901, epoch: 929, range: 904,
  });
});

for (const fixture of fixtures) {
  const label = 'case-' + fixture.name.split('.').at(-1);
  test('preserves metadata, instruction and every pre/post byte for ' + fixture.name, () => {
    const records = readAccounts(output);
    const pre = output.match(new RegExp('^' + label + '-pre = ([^\u005cn]+)', 'm'))[1];
    const mapped = new Map(Array.from(pre.matchAll(/\) (\d+) (account-\d+)/g),
      ([, address, record]) => [decodeKey(address), records.get(record)]));
    assert.equal(mapped.size, 7);
    for (const account of fixture.accounts) assert.deepEqual(mapped.get(account.address), accountFields(account));

    const [, programId, accountList, signerList, writableList, slot] = output.match(new RegExp(
      label + '-ix = record \\{ prog = (\\d+); accs = \\[([^\\]]*)\\];\\s*' +
        'signers = \\[([^\\]]*)\\]; writable = \\[([^\\]]*)\\];\\s*ixd = \\[ 14 \\]; slot = (\\d+); slot_ok = omega',
    ));
    const [ix] = fixture.transaction.instructions;
    assert.equal(decodeKey(programId), ix.programId);
    assert.deepEqual(decodeList(accountList).map(decodeKey), ix.accounts.map((a) => a.pubkey));
    assert.deepEqual(decodeList(signerList).map(decodeKey), fixture.transaction.signers);
    assert.deepEqual(decodeList(writableList).map(decodeKey), ix.accounts
      .filter((a) => a.isWritable || a.pubkey === fixture.transaction.feePayer).map((a) => a.pubkey));
    assert.equal(slot, fixture.runtime.clock.slot);

    const effects = Array.from(output.matchAll(new RegExp('^pub ' + label +
      '-(?:holder|curve|lot|settlement|release|recipient|quote) : ' + label +
      '-post (\\d+) ≡ (account-\\d+)\\nunfolding K\\n', 'gm')));
    assert.equal(effects.length, fixture.accounts.length);
    for (const [, address, reference] of effects) {
      const pubkey = decodeKey(address);
      const expected = fixture.expect.accounts.find((a) => a.address === pubkey) ??
        fixture.accounts.find((a) => a.address === pubkey);
      assert.deepEqual(records.get(reference), accountFields(expected));
    }
    const status = fixture.expect.error ? label + '-result ≡ err ' + fixture.expect.error.code :
      'succeeded ' + label + '-result ≡ true';
    assert.ok(output.includes('pub ' + label + '-status : ' + status + '\nunfolding K\n'));
  });
}

test('rejects a changed payout byte, failure code, frame assertion or instruction', () => {
  const changedPayout = structuredClone(fixtures[1]);
  const victim = changedPayout.expect.accounts.find((a) => a.address === changedPayout.accounts[5].address);
  const bytes = Buffer.from(victim.data, 'base64');
  bytes[64] ^= 1;
  victim.data = bytes.toString('base64');
  assert.throws(() => exportCollectSuite([changedPayout]), /projected recipient record differs/);

  const changedError = structuredClone(fixtures[4]);
  changedError.expect.error.code = 901;
  assert.throws(() => exportCollectSuite([changedError]), /projected result differs/);

  const changedFrame = structuredClone(fixtures[0]);
  const curve = {...changedFrame.accounts[1], exists: true};
  const curveBytes = Buffer.from(curve.data, 'base64');
  curveBytes[399] ^= 1;
  curve.data = curveBytes.toString('base64');
  changedFrame.expect.unchanged = changedFrame.expect.unchanged.filter((a) => a !== curve.address);
  changedFrame.expect.accounts.push(curve);
  assert.throws(() => exportCollectSuite([changedFrame]), /projected curve record differs/);

  const changedIx = structuredClone(fixtures[0]);
  changedIx.transaction.instructions[0].data = 'AA==';
  assert.throws(() => exportCollectSuite([changedIx]), /expected one CollectLocked/);
});
