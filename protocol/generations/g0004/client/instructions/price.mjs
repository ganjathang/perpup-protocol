// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Instructions of the pool price program. Data and account lists as `sources/price/PerpUpG0004/Price/Program.lean`
// states them.
import {COMPUTE_BUDGET_PROGRAM, TOKEN_PROGRAM} from '../addresses.mjs';
import {findProgramAddress, keyBytes} from '../../../../../client/lib/solana.mjs';
import {pack, unpack} from '../bytes.mjs';
import {payer, readonly, writable} from './metas.mjs';

export const PRICE_OP = {init: 0, initHop: 1, refresh: 2, refreshHop: 3, initPyth: 4, refreshPyth: 5};
/** The venue of a pool, as the price account keeps it at 233 and 234. */
export const VENUE = {raydiumV4: 0, raydiumCpmm: 1, whirlpool: 2, pumpSwap: 3};
export const PUMPSWAP_CONFIG = 'ADyA8hdefvWN2dbGGWFotbzWxrAvLW83WG6QCVXvJKqw';
export const WHIRLPOOL_PROGRAM = 'whirLbMiicVdio4qvUfM5KAg6Ct8VwpYzGff3uctyCc';
/** Where each venue's pool names its two vaults and its LP mint, `null` for a venue without one; "coin" and "pc" are the
 * pool's two tokens in its order. */
const POOL = {
  [VENUE.raydiumV4]: {size: 752, coinVault: 336, pcVault: 368, lpMint: 464},
  [VENUE.raydiumCpmm]: {size: 637, coinVault: 72, pcVault: 104, lpMint: 136},
  [VENUE.whirlpool]: {size: 653, coinVault: 133, pcVault: 213, lpMint: null},
  // anybody can extend a PumpSwap pool, so a longer one is one too
  [VENUE.pumpSwap]: {atLeast: 287, coinVault: 139, pcVault: 171, lpMint: 107},
};

/** The accounts of one pool `{address, venue, data}` in the order the program takes them, or null when the data is no
 * pool of the venue. */
export function poolAccounts({address, venue, data}) {
  const layout = POOL[venue];
  if (!layout || (layout.atLeast ? data.length < layout.atLeast : data.length !== layout.size)) return null;
  return [address, ...[layout.coinVault, layout.pcVault, layout.lpMint]
    .map(at => at === null ? null : unpack('key', data, at))];
}

/**
 * What `Init` takes in a pool's fourth place beyond `poolAccounts`: the `Oracle` of a Whirlpool with adaptive fees, one
 * whose fee tier (43) is not its tick spacing (41). Its swaps open at the time that account names.
 */
export function openingAccount({address, venue, data}) {
  if (venue !== VENUE.whirlpool || data.readUInt16LE(41) === data.readUInt16LE(43)) return null;
  return findProgramAddress([Buffer.from('oracle'), keyBytes(address)], WHIRLPOOL_PROGRAM).address;
}

/**
 * `places` with every `null`, a place that the program does not read, filled with a program that the packet already
 * names: the price program, then Compute Budget, then the Token program, each at most once and none that the
 * instruction already has, because the program refuses an account named twice.
 */
export function filled(priceProgram, places) {
  const taken = new Set(places);
  const spare = [priceProgram, COMPUTE_BUDGET_PROGRAM, TOKEN_PROGRAM].filter(program => !taken.has(program));
  return places.map(place => {
    const address = place ?? spare.shift();
    if (!address) throw new Error('no program is left to fill an unused place');
    return address;
  });
}

/** The four places of one pool; at `Init` the fourth of a Whirlpool may hold its `Oracle`. */
const placesOf = (pool, opening) => {
  const accounts = poolAccounts(pool);
  if (!accounts) throw new Error(`${pool.address} is no pool of venue ${pool.venue}`);
  return opening ? accounts.map((account, place) => place === 3 ? account ?? openingAccount(pool) : account) : accounts;
};
/** The places of the pool and of the hop pool, and the shared one, where a PumpSwap pool has its configuration. */
const sources = (priceProgram, pool, hop, opening) => {
  const shared = [pool, hop].some(of => of?.venue === VENUE.pumpSwap) ? PUMPSWAP_CONFIG : null;
  return filled(priceProgram, [...placesOf(pool, opening), ...(hop ? placesOf(hop, opening) : []), shared]).map(readonly);
};

/**
 * What it costs to move a pool's price now, in raw units of its quote, as the program measures it: what a pool with
 * reserves holds of the quote for itself, and what a Whirlpool's active liquidity gives at the current price, never its
 * vaults. `quoteFirst` says that the quote is the pool's first token. `vaults` are the data of its two vaults, which a
 * Whirlpool does not need.
 */
export function quoteDepth({venue, data}, quoteFirst, vaults) {
  const word = at => data.readBigUInt64LE(at);
  if (venue === VENUE.whirlpool) {
    const liquidity = word(49) + (word(57) << 64n);
    const root = word(65) + (word(73) << 64n);
    return quoteFirst ? (liquidity << 64n) / root : (liquidity * root) >> 64n;
  }
  const amount = vaults[quoteFirst ? 0 : 1].readBigUInt64LE(64);
  if (venue === VENUE.raydiumV4) return amount - word(quoteFirst ? 192 : 200);
  if (venue === VENUE.raydiumCpmm) {
    const owed = quoteFirst ? [341, 357, 397] : [349, 365, 405];
    return owed.reduce((left, at) => left - word(at), amount);
  }
  if (venue === VENUE.pumpSwap) return quoteFirst ? amount : amount - word(271) - word(279);
  throw new Error(`no venue ${venue}`);
}

/** The exponent of the least depth that is proposed: the largest power of two within a quarter of today's depth, or 0 for
 * none where the depth is too small for one. The opener may choose another, up to 63. */
export function proposedDepth(depth) {
  const quarter = depth / 4n;
  return quarter < 2n ? 0 : Math.min(63, quarter.toString(2).length - 1);
}

/** Where each venue's pool names its two tokens' mints, in its order. */
const MINTS = {[VENUE.raydiumV4]: [400, 432], [VENUE.raydiumCpmm]: [168, 200], [VENUE.whirlpool]: [101, 181],
  [VENUE.pumpSwap]: [43, 75]};
/** The quote mints that the program compiles in. */
export const QUOTE_MINTS = {usdc: 'EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v', wsol: 'So11111111111111111111111111111111111111112'};

/** The least depth of a pool as `Init` takes it: what the opener named, or else the proposal from today's depth. No
 * minimum is fixed for good without the opener saying so: where none can be proposed, 0 has to be named. */
function minimumOf(pool, quote, named) {
  if (named !== undefined) return named;
  if (pool.venue !== VENUE.whirlpool && !pool.vaults) {
    throw new Error(`give the data of the two vaults of ${pool.address} (pool.vaults), or name its least depth, 0 for none`);
  }
  const [first, second] = MINTS[pool.venue].map(at => unpack('key', pool.data, at));
  if (first !== quote && second !== quote) throw new Error(`${pool.address} is no pool against ${quote}`);
  const proposed = proposedDepth(quoteDepth(pool, first === quote, pool.vaults));
  if (!proposed) throw new Error(`${pool.address} has too little depth for a minimum: name 0 to open it without one`);
  return proposed;
}

/**
 * `depth` and `hopDepth` are the least quote depth of the pool and of the hop pool, each the exponent of a power of two
 * in that pool's raw quote units, 0 for none: see `quoteDepth` and `proposedDepth`. Below it the price account takes no
 * look. Fixed for good. Left out, each is proposed from the pool as it stands (a pool with reserves then needs `vaults`,
 * the data of its two vaults, from the same read as `data`); 0 is taken only when the opener names it.
 *
 * `Init` of one pool against USDC, or with `hop` (wSOL / USDC) `InitHop`. `price` is a new account of 304 bytes owned
 * by the program, and signs. `sampling` is fixed for good.
 */
export const initPrice = ({priceProgram, price, pool, hop, baseMint, unit, sampling, depth, hopDepth}) => ({
  programId: priceProgram,
  keys: [payer(price), ...sources(priceProgram, pool, hop, true), readonly(baseMint)],
  data: pack(['u8', hop ? PRICE_OP.initHop : PRICE_OP.init], ['i8', unit], ['u8', pool.venue], ['u8', hop?.venue ?? 0],
    ['u8', minimumOf(pool, hop ? QUOTE_MINTS.wsol : QUOTE_MINTS.usdc, depth)],
    ['u8', hop ? minimumOf(hop, QUOTE_MINTS.usdc, hopDepth) : 0], ['bytes:2', [0, 0]],
    ...['restSlots', 'restSeconds', 'gapSlots', 'capBps', 'nMin', 'nInit', 'confFloorBps', 'confCapBps']
      .map(name => ['u16', sampling[name]])),
});

/** `Refresh` of one pool, or with `hop` `RefreshHop`. Anyone may send it. */
export const refreshPrice = ({priceProgram, price, pool, hop}) => ({
  programId: priceProgram,
  keys: [writable(price), ...sources(priceProgram, pool, hop)],
  data: pack(['u8', hop ? PRICE_OP.refreshHop : PRICE_OP.refresh]),
});

export const refreshPyth = ({priceProgram, price, source}) =>
  ({programId: priceProgram, keys: [writable(price), readonly(source)], data: pack(['u8', PRICE_OP.refreshPyth])});
