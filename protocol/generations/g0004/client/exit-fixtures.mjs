// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Accounts of one coin for the client's tests: a curve that is open, its DEX and a wallet's portfolio, and a node that
// answers from them as a public one would.
import {curveAddresses, releasedCurveAddresses} from './addresses.mjs';
import {offerId, offerKey} from './offer.mjs';
import {decodeBase58, encodeBase58} from '../../../../client/lib/solana.mjs';

import {MAGIC, SIZE} from './core-accounts.mjs';

export const address = n => encodeBase58(Buffer.alloc(32, n));
export const SITE = Object.fromEntries(['register', 'curve', 'wrapper', 'core', 'adapterProgram', 'matcherProgram', 'dex', 'vault', 'quoteMint',
  'tokenProgram', 'mint'].map((name, i) => [name, address(i + 1)]).concat([['epoch', 0], ['layout', 'g0004'],
  ['terms', {target: 500_000_000n, curveFee: 95n, tradingFee: 25n, leverage: 3n, priceAccount: address(42), kind: 0n}]]));
/** The same as a configuration file has it. */
export const CONFIG = {...SITE, terms: {target: '500000000', curveFee: 95, tradingFee: 25, leverage: 3, priceAccount: address(42), kind: 0}};
export const PORTFOLIO = address(41);


const put = (data, offset, key) => decodeBase58(key, 32).copy(data, offset);

/** The same coin as the released line has it: its curve belongs to the coin alone, so the site names no terms. */
const {terms: _, ...unnamed} = SITE;
export const RELEASED_SITE = {...unnamed, layout: 'g0003'};

/** An open curve of the coin in the line of `site`: the fields that the client reads, at their places behind the magic. */
function openCurve({terms}) {
  const data = Buffer.alloc(terms ? 688 : 576);
  data.write(terms ? 'PUCURVE9' : 'PUCURVE7', 'latin1');
  put(data, 16, SITE.mint);
  put(data, 48, address(30));
  if (terms) {
    data.writeBigUInt64LE(terms.target, 176);
    data.writeBigUInt64LE(terms.curveFee, 208);
    data.writeBigUInt64LE(terms.tradingFee, 216);
    offerId({coin: SITE.mint, ...terms}).copy(data, 576);
    data.writeBigUInt64LE(terms.leverage, 648);
    data.writeUInt8(Number(terms.kind), 14);
    put(data, 656, terms.priceAccount);
  }
  return {owner: SITE.curve, data};
}
const curveAt = ({terms}) => (terms ? curveAddresses(SITE.curve, offerKey({coin: SITE.mint, ...terms}), SITE.epoch)
  : releasedCurveAddresses(SITE.curve, SITE.mint, SITE.epoch)).curve;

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

/** The accounts of the coin by address, in the line of `site`. */
export const coin = (owner, site = SITE) => new Map([[curveAt(site), openCurve(site)], [SITE.dex, dex()],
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

/** A finished record of pools for `coin`, as the price program `priceProgram` leaves it after `Init`, at `address`: what a
 * curve opens on. */
export function sourceRecord(address, coin, priceProgram) {
  const data = Buffer.alloc(304);
  data.writeBigUInt64LE(0xcdf47e9d6323f122n, 0);
  data[40] = 1;
  decodeBase58(coin, 32).copy(data, 41);
  data.writeUInt32LE(0xfffffffa, 89);
  [16, 4, 150, 50, 4, 90, 5, 500].forEach((value, i) => data.writeUInt16LE(value, 109 + 2 * i));
  data.writeUInt16LE(3, 288);
  return {address, owner: priceProgram, data};
}
