// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

import {createHash} from 'node:crypto';
import {SYSTEM_PROGRAM} from '../addresses.mjs';
import {isKey, pack, unpack} from '../bytes.mjs';
import {PORTFOLIO_SIZE} from '../core-accounts.mjs';
import {payer, readonly, signer, writable} from './metas.mjs';

const MAX_SEED = 32;

/** The System seeded account of the wallet for any seed of up to 32 bytes. A receiver of takeovers serves many markets and has one of its own. */
export function seededAddress(seed, trader, core) {
  if (typeof seed !== 'string' || !seed.length || Buffer.byteLength(seed) > MAX_SEED || !isKey(trader) || !isKey(core)) throw new TypeError('Invalid trading account address');
  const digest = createHash('sha256').update(pack(['key', trader])).update(seed).update(pack(['key', core])).digest();
  return {seed, portfolio: unpack('key', digest, 0)};
}

/** The wallet is the base of a System seeded account, using the first 32 characters of the curve address. */
export function tradingAddress(curve, trader, core) {
  if (!isKey(curve)) throw new TypeError('Invalid trading account address');
  return seededAddress(curve.slice(0, MAX_SEED), trader, core);
}

/** Allocates and initializes atomically. The payer is also the base, so the seeded account does not sign. `seed` takes the place of the curve's. */
export function createTradingAccount(c, {curve, seed: own, trader, rent, funded = 0n}) {
  if (typeof rent !== 'bigint' || rent <= 0n || typeof funded !== 'bigint' || funded < 0n) {
    throw new RangeError('Rent and existing funds must be valid BigInts');
  }
  const {seed, portfolio} = own === undefined ? tradingAddress(curve, trader, c.core) : seededAddress(own, trader, c.core);
  const seeded = [['key', trader], ['u64', seed.length], [`bytes:${seed.length}`, Buffer.from(seed)]];
  const allocation = [['u64', PORTFOLIO_SIZE], ['key', c.core]];
  const system = (keys, ...fields) => ({programId: SYSTEM_PROGRAM, data: pack(...fields), keys});
  const destination = writable(portfolio);
  const rentLamports = funded < rent ? rent - funded : 0n;
  const create = funded === 0n ? [
    system([payer(trader), destination], ['u32', 3], ...seeded, ['u64', rent], ...allocation),
  ] : [
    ...(rentLamports ? [system([payer(trader), destination], ['u32', 2], ['u64', rentLamports])] : []),
    system([destination, signer(trader)], ['u32', 9], ...seeded, ...allocation),
  ];
  return {portfolio, rentLamports, instructions: [...create, initTradingAccount(c, {portfolio, trader})]};
}

/** Initializes a freshly allocated, Core-owned portfolio. Only the trader signs. */
export const initTradingAccount = (c, {portfolio, trader}) => ({programId: c.core,
  data: pack(['u8', 5]), keys: [writable(c.dex), writable(portfolio), signer(trader)]});

function collateral(c, op, {portfolio, trader, tokenAccount, amount, markets = []}) {
  if (typeof amount !== 'bigint' || amount <= 0n) throw new RangeError('Collateral must be a positive BigInt');
  return {programId: c.core, data: pack(['u8', op], ['u64', amount]),
    keys: [writable(c.dex), writable(portfolio), signer(trader), writable(tokenAccount), readonly(c.quoteMint),
      writable(c.vault), readonly(c.tokenProgram), ...[...new Set(markets)].map(readonly)]};
}

export const depositCollateral = (c, {portfolio, trader, tokenAccount, amount}) =>
  collateral(c, 6, {portfolio, trader, tokenAccount, amount});

/** Pass every market with an open leg, refreshed at its current mark before this instruction. */
export const withdrawCollateral = (c, details) => collateral(c, 7, details);
