// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Local fixture only, matching GraduateAggregateTest.rs on a moving bank.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {setTimeout as delay} from 'node:timers/promises';
import {Keypair, keyBytes, findProgramAddress} from '../client/lib/solana.mjs';
import {CLOCK_SYSVAR, SYSTEM_PROGRAM} from '../client/lib/perpup.mjs';
import {FIXTURE_LABEL} from '../protocol/generations/g0001/sources/feed/feed-constants.mjs';

export function fixtureRound({programId, payer, mint, pools, send, read}) {
  const signer = new Keypair(createHash('sha256').update(FIXTURE_LABEL).digest());
  const lotExp = -9;
  const pda = (...seeds) => findProgramAddress(seeds, programId).address;
  const feed = pda(Buffer.from('mfed'), keyBytes(mint), Buffer.of(lotExp));
  const records = pools.map((pool, i) => pda(Buffer.of(101, 118, i + 1, 0), keyBytes(mint), keyBytes(pool)));
  const ix = (code, accounts) => ({
    programId, data: Buffer.of(code),
    keys: [payer, ...accounts, SYSTEM_PROGRAM].map((pubkey, i) => ({pubkey, isSigner: i === 0, isWritable: i < 2})),
  });
  let last = 0n;
  return async function publish({aggregate = false} = {}) {
    let slot, unix;
    for (let tries = 0; tries < 20; tries++) {
      const clock = await read(CLOCK_SYSVAR);
      slot = clock.readBigUInt64LE(0);
      unix = clock.readBigInt64LE(32);
      if (unix > last) break;
      await delay(250);
    }
    assert.ok(unix > last, 'fresh local clock required');
    last = unix;
    const instructions = pools.flatMap((pool, i) => {
      const body = Buffer.alloc(256);
      body.write('PERPUP_FEED_OBS2');
      ['EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG', programId, mint, pool, pools[1 - i]]
        .forEach((key, j) => keyBytes(key).copy(body, 16 + 32 * j));
      body.writeUInt16LE(i + 1, 176);
      body.writeUInt16LE(2 - i, 178);
      body.set([9, 6, lotExp, 0], 180);
      [[10_000_200n, 10_000_400n][i], [1000n, 2000n][i], [8_000_000_011n, 9_000_000_019n][i],
        300_001_000n + slot, unix, slot].forEach((value, j) => body.writeBigUInt64LE(value, 184 + 8 * j));
      const header = Buffer.alloc(16);
      header[0] = 1;
      [48, 65535, 16, 65535, 112, 256, 65535].forEach((offset, j) => header.writeUInt16LE(offset, 2 + j * 2));
      return [{programId: 'Ed25519SigVerify111111111111111111111111111', keys: [],
        data: Buffer.concat([header, signer.publicKeyBytes, signer.sign(body), body])},
        ix(0, [records[i], 'Sysvar1nstructions1111111111111111111111111'])];
    });
    if (aggregate) instructions.push(ix(1, [feed, ...records]));
    await send(instructions);
    for (const address of records) {
      const data = await read(address);
      assert.equal(data.toString('ascii', 0, 8), 'PUEVID03');
      assert.equal(data.readBigUInt64LE(144), unix);
    }
    if (aggregate) assert.equal((await read(feed)).readBigUInt64LE(73), 10_000_300n);
    return {records: [...records], feed, pools: [...pools], lotExp, slot, unix};
  };
}
