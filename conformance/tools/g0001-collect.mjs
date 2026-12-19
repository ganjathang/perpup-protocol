// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import {decodeBase58, encodeBase58, findProgramAddress} from '../../client/lib/solana.mjs';
import {writeDraftSuite} from './g0001-suite.mjs';

const template = JSON.parse(readFileSync(new URL('../fixtures/curve-first-1/launch.buy.first-purchase.json', import.meta.url)));
const holder = template.transaction.feePayer;
const token = template.runtime.assumedPrograms[0].address;
const system = encodeBase58(Buffer.alloc(32));
const recipient = encodeBase58(Buffer.alloc(32, 73));
const key = address => decodeBase58(address, 32);
const account = (address, owner, bytes, lamports = 10_000_000) =>
  ({address, owner, executable: false, lamports: String(lamports), data: bytes.toString('base64')});

export function collectVectors(program, quote, referenceSha256) {
  const mint = Buffer.alloc(32, 32);
  const pda = (tag, ...seeds) => findProgramAddress([Buffer.from(tag), ...seeds], program);
  const curve = pda('curv', mint, Buffer.from([1, 0]));
  const release = pda('resc', key(curve.address));
  const epoch = Buffer.alloc(8);
  epoch.writeBigUInt64LE(4294967297n);
  const number = Buffer.from([23, 0, 0, 128]);
  const lot = pda('lot_', key(curve.address), key(holder), epoch, number);
  const end = pda('lend', key(curve.address), epoch);
  const c = Buffer.alloc(408);
  c.write('PUCURVE3');
  c[8] = 2;
  c[9] = curve.bump;
  c[12] = 1;
  mint.copy(c, 16);
  key(release.address).copy(c, 288);
  c.writeBigUInt64LE(4294967298n, 400);
  const q = Buffer.alloc(82);
  q[44] = 6;
  q[45] = 1;
  function balance(address, owner, value) {
    const bytes = Buffer.alloc(165);
    key(quote).copy(bytes);
    key(owner).copy(bytes, 32);
    bytes.writeBigUInt64LE(value, 64);
    bytes[108] = 1;
    return account(address, token, bytes);
  }
  function vector(name, rule, start, shares, total, pool, escrow, edit, error) {
    const l = Buffer.alloc(104);
    l.write('PULOT001');
    l[8] = lot.bump;
    number.copy(l, 12);
    epoch.copy(l, 16);
    key(curve.address).copy(l, 24);
    key(holder).copy(l, 56);
    l.writeBigUInt64LE(start, 88);
    l.writeBigUInt64LE(shares, 96);
    const e = Buffer.alloc(32);
    e.write('PULEND01');
    epoch.copy(e, 8);
    e.writeBigUInt64LE(total, 16);
    e.writeBigUInt64LE(pool, 24);
    edit?.(l, e);
    const due = error ? 0n : (start + shares) * pool / total - start * pool / total;
    const wallet = amount => account(holder, system, Buffer.alloc(0), amount);
    const source = value => balance(release.address, curve.address, value);
    const destination = value => balance(recipient, holder, value);
    const accounts = [wallet(10_000_000), account(curve.address, program, c), account(lot.address, program, l),
      account(end.address, program, e), source(escrow), destination(0n), account(quote, token, q)];
    const metas = [...accounts.map(a => a.address), token].map((pubkey, i) =>
      ({pubkey, isSigner: i === 0, isWritable: [2, 4, 5].includes(i)}));
    const paid = Buffer.from(l);
    paid[9] = 1;
    const changed = [wallet(9_995_000)];
    if (!error) changed.push(account(lot.address, program, paid));
    if (due) changed.push(source(escrow - due), destination(due));
    const unchanged = accounts.filter(a => !changed.some(b => a.address === b.address)).map(a => a.address);
    const expect = {status: error ? 'failure' : 'success', unchanged, accounts: changed.map(a => ({...a, exists: true}))};
    if (error) expect.error = {scope: 'instruction', instructionIndex: 0, type: 'Custom', code: error};
    return {
      $spdx: template.$spdx, format: template.format, name: 'launch.collect.' + name,
      description: rule, kind: 'specification', rule: 'Generation 1 SPEC 10.5: ' + rule,
      tags: ['launch', 'collect'], runtime: template.runtime, accounts, expect,
      programs: [{role: 'launch', address: program, referenceSha256}],
      transaction: {version: 'legacy', feePayer: holder, signers: [holder],
        instructions: [{programId: program, accounts: metas, data: 'Dg=='}]},
    };
  }
  const max = (1n << 64n) - 1n;
  return [
    vector('rounded-zero', 'A zero allocation still consumes the lot.', 0n, 1n, 3n, 2n, 2n),
    vector('carry', 'The second interval receives the rounding carry.', 1n, 2n, 3n, 2n, 2n),
    vector('last', 'A late collector can take the remaining balance.', 2n, 1n, 3n, 2n, 1n),
    vector('wide', 'Use both words of each endpoint product.', max - 3n, 3n, max, max - 1n, 3n),
    vector('already-paid', 'A collected lot cannot pay twice.', 1n, 2n, 3n, 2n, 2n, l => l[9] = 1, 930),
    vector('owner', 'Only the recorded holder may collect.', 1n, 2n, 3n, 2n, 2n, l => l[56]++, 901),
    vector('epoch', 'Reject a different settlement epoch.', 1n, 2n, 3n, 2n, 2n, (_, e) => e[8]++, 929),
    vector('range', 'The lot cannot exceed the epoch supply.', 2n, 2n, 3n, 2n, 2n, null, 904),
  ];
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const [program, quote, elf, dir] = process.argv.slice(2);
  writeDraftSuite(elf, dir, 'launch', 'Generation 1 CollectLocked with SPL Token.',
    hash => collectVectors(program, quote, hash));
}
