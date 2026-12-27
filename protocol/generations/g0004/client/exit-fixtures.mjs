// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Accounts of one coin for the client's tests: a curve that is open, its DEX and a wallet's portfolio, and a node that
// answers from them as a public one would.
import {curveAddresses} from '../../g0003/client/addresses.mjs';
import {decodeBase58, encodeBase58} from '../../../../client/lib/solana.mjs';

import {MAGIC, SIZE} from './core-accounts.mjs';
import {acceptLocal} from './deployments.mjs';

export const address = n => encodeBase58(Buffer.alloc(32, n));
export const SITE = Object.fromEntries(['register', 'curve', 'wrapper', 'core', 'adapterProgram', 'matcherProgram', 'dex', 'vault', 'quoteMint',
  'tokenProgram', 'mint'].map((name, i) => [name, address(i + 1)]).concat([['epoch', 0]]));
export const PORTFOLIO = address(41);
// The made-up programs of these tests are in no release record.
acceptLocal(SITE.core);

const put = (data, offset, key) => decodeBase58(key, 32).copy(data, offset);

/** An open curve of the coin: the fields that the client reads, at their places behind the magic. */
function openCurve() {
  const data = Buffer.alloc(576);
  data.write('PUCURVE7', 'latin1');
  put(data, 16, SITE.mint);
  put(data, 48, address(30));
  return {owner: SITE.curve, data};
}

export function portfolio(owner, capital = 7n) {
  const data = Buffer.alloc(SIZE.portfolio);
  data.writeUInt32LE(MAGIC.portfolio, 0);
  put(data, 8, SITE.dex);
  put(data, 40, owner);
  data.writeBigUInt64LE(capital, 104);
  return {owner: SITE.core, data};
}

export function dex() {
  const data = Buffer.alloc(SIZE.dex);
  data.writeUInt32LE(MAGIC.dex, 0);
  put(data, 8, SITE.quoteMint);
  put(data, 40, SITE.vault);
  return {owner: SITE.core, data};
}

/** The accounts of the coin by address. */
export const coin = owner => new Map([[curveAddresses(SITE.curve, SITE.mint, SITE.epoch).curve, openCurve()], [SITE.dex, dex()],
  [PORTFOLIO, portfolio(owner)]]);

/** Every blockhash that a node hands out is another one. */
let blockhashes = 100;
export const rentAt = rate => async size => Number((128n + BigInt(size)) * rate);

/**
 * A connection over `accounts`. `status` answers a signature, `submit` takes a sent transaction, `height` and `slot`
 * are the finalized bank's, `seen` the slot at which a status is answered.
 */
export function connection(accounts, {status = () => null, submit = () => {}, height = 1, slot = 100, seen = slot, genesis = address(70),
  simulate = () => null} = {}) {
  const calls = {blockhash: 0, sent: []};
  const clock = Buffer.alloc(40);
  return {calls,
    getMultipleAccounts: async keys => ({value: keys.map(k => accounts.get(k) ?? null)}),
    getProgramAccounts: async () => [],
    getMinimumBalanceForRentExemption: rentAt(2_000n),
    getAccountInfo: async () => ({data: clock}),
    getGenesisHash: async () => genesis,
    getLatestBlockhash: async () => { calls.blockhash += 1; return {blockhash: address(blockhashes++), lastValidBlockHeight: 10}; },
    call: async (method, params) => ({getEpochInfo: () => ({absoluteSlot: slot, blockHeight: height}),
      getSignatureStatuses: () => ({context: {slot: seen}, value: [status(params[0][0])]})})[method](),
    simulate: async (wire, {addresses = []} = {}) => ({err: simulate(), logs: [], unitsConsumed: 1,
      accounts: addresses.map(k => accounts.get(k)?.data ?? null)}),
    sendRawTransaction: async wire => { calls.sent.push(wire); await submit(wire); },
  };
}
