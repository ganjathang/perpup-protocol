// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import {encodeBase58} from '../../client/lib/solana.mjs';
import {writeDraftSuite} from './g0001-suite.mjs';

const template = JSON.parse(readFileSync(new URL('../fixtures/curve-first-1/feed.aggregate.writes-market-feed.json', import.meta.url)));
const payer = template.transaction.feePayer;
const system = template.runtime.assumedPrograms[0].address;
const market = Buffer.alloc(32, 24);
const portfolio = Buffer.alloc(32, 25);
const account = (address, owner, data, lamports = 10_000_000) =>
  ({address, owner, lamports: String(lamports), executable: false, data: data.toString('base64')});

export function positionVectors(program, core, referenceSha256) {
  function vector(name, rule, side, basis, edit, error) {
    const p = Buffer.alloc(976);
    const m = Buffer.alloc(464);
    p.write('PFLO');
    m.write('MKTP');
    p.fill(26, 24, 56);
    m.fill(26, 16, 48);
    function leg(index, direction, quantity) {
      const row = p.subarray(144 + index * 104, 248 + index * 104);
      row[0] = 1;
      row[1] = direction;
      market.copy(row, 16);
      row.writeBigUInt64LE(quantity, 48);
      return row;
    }
    const row = leg(7, 1, 21n);
    for (const offset of [208, 216, 224, 232]) m.writeBigUInt64LE(21n, offset);
    edit?.({p, m, row, leg});
    const data = Buffer.alloc(10);
    data[0] = 17;
    data[1] = side;
    data.writeBigUInt64LE(basis, 2);
    const wallet = amount => account(payer, system, Buffer.alloc(0), amount);
    const unchanged = [portfolio, market].map(key => encodeBase58(key));
    const accounts = unchanged.map(pubkey => ({pubkey, isSigner: false, isWritable: false}));
    const expect = {status: error ? 'failure' : 'success', unchanged, accounts: [{...wallet(9_995_000), exists: true}]};
    if (error) expect.error = {scope: 'instruction', instructionIndex: 0, type: 'Custom', code: error};
    return {
      $spdx: template.$spdx, format: template.format, name: 'launch.position.' + name,
      description: rule, kind: 'specification', rule: 'Generation 1 AssertPosition: ' + rule,
      tags: ['launch', 'position'], runtime: template.runtime,
      programs: [{role: 'launch', address: program, referenceSha256}],
      accounts: [wallet(10_000_000), account(unchanged[0], core, p), account(unchanged[1], core, m)],
      transaction: {version: 'legacy', feePayer: payer, signers: [payer],
        instructions: [{programId: program, accounts, data: data.toString('base64')}]},
      expect,
    };
  }
  return [
    vector('last', 'Find the eighth leg independently of the count.', 1, 21n),
    vector('short', 'An unrelated active leg does not change the result.', 2, 21n,
      ({row, leg}) => { row[1] = 2; leg(0, 1, 4n)[16]++; }),
    vector('absent', 'Inactive data does not prevent a flat close.', 0, 0n, ({row}) => row[0] = 0),
    vector('flat', 'Pending profit and reduced open interest permit a flat close.', 0, 0n,
      ({leg, m}) => { leg(7, 0, 0n)[64] = 9; m[208]--; }),
    vector('invalid', 'Reject a nonzero flat basis before account checks.', 0, 1n, ({p}) => p[0]++, 902),
    vector('zero', 'An open position requires positive basis.', 2, 0n, null, 902),
    vector('side', 'Reject an unknown side.', 3, 21n, null, 902),
    vector('dex', 'The market and portfolio must share a DEX.', 1, 21n, ({m}) => m[47]++, 901),
    vector('duplicate', 'Reject duplicate matching legs before the interest check.', 1, 21n,
      ({leg, m}) => { leg(0, 1, 21n); m[216]--; }, 901),
    vector('interest', 'Check the opposite side before comparing quantity.', 1, 23n, ({m}) => m[216]--, 925),
    vector('missing', 'An open assertion needs an active leg.', 1, 21n, ({row}) => row[0] = 0, 926),
    vector('unexpected', 'An open leg prevents a flat close.', 0, 0n, null, 926),
    vector('quantity', 'All eight bytes of the basis must agree.', 1, 21n + (1n << 56n), null, 926),
    vector('direction', 'Matching quantity alone is insufficient.', 2, 21n, null, 926),
  ];
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const [program, core, elf, dir] = process.argv.slice(2);
  writeDraftSuite(elf, dir, 'launch', 'Generation 1 AssertPosition, computed from the specification.',
    hash => positionVectors(program, core, hash));
}
