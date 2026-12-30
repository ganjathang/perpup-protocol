// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//
// What the client reads and builds for the state of one offer, for the harness to compare with what the
// programs do. Usage: node reopen-vectors.mjs <inputs as JSON>
import {decodeConfig, decodeCurve} from './curve-accounts.mjs';
import {decodeMarketRecord, decodeMintSlot, markEmptied, newCurve, open, sharesOfPool} from './reopen.mjs';

const input = JSON.parse(process.argv[2]);
const bytes = hex => (hex ? Buffer.from(hex, 'hex') : null);
const record = input.record ? decodeMarketRecord(bytes(input.record)) : null;
const slot = input.slot ? decodeMintSlot(bytes(input.slot)) : null;
const state = {
  config: decodeConfig(bytes(input.config)), slot, record,
  holder: input.holder ? decodeCurve(bytes(input.holder)) : null,
  shares: input.pool ? sharesOfPool(bytes(input.pool), bytes(input.shareMint)) : null,
  terminal: input.terminal,
};
const answer = newCurve(state);
const built = ix => ({program: ix.programId, keys: ix.keys.map(k => [k.pubkey, k.isSigner, k.isWritable]), data: Buffer.from(ix.data).toString('hex')});
const platform = input.platform;

process.stdout.write(JSON.stringify({
  possible: answer.possible, next: answer.next, reason: answer.reason ?? null, epoch: answer.epoch ?? null,
  emptied: record?.emptied ?? null,
  markEmptied: record && built(markEmptied(platform.register,
    {offer: record.offer, epoch: record.epoch, verifier: input.verifier, release: record.release, market: record.market, pool: record.pool, shareMint: record.shareMint})),
  open: built(open(platform, {
    source: {address: input.terms.priceAccount, owner: platform.priceProgram, data: Buffer.from(input.source, 'hex')},
    coin: input.mint, epoch: answer.epoch ?? 0, payer: input.payer, rentBase: BigInt(input.rentBase), rentPerByte: BigInt(input.rentPerByte),
    ...Object.fromEntries(Object.entries(input.terms).map(([name, value]) => [name, name === 'priceAccount' ? value : BigInt(value)])), slotFund: BigInt(input.slotFund), lastInstance: slot ? slot.lastInstance : null,
    // A curve in the slot can only be passed by its own address: the opening takes the slot from it.
    holder: slot && slot.fundingCurve !== '11111111111111111111111111111111' ? slot.fundingCurve : null,
  })),
}));
