// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The price that the pool price program calculates from the accounts of one read, as `Program.lean` does, so that a page
// or a keeper does not copy the arithmetic. The harness holds it to the program's stored prices to the unit.
import {TOKEN_PROGRAM} from '../addresses.mjs';
import {unpack} from '../bytes.mjs';
import {MINTS, PUMPSWAP_CONFIG, QUOTE_MINTS, STORED_ROOT, TOKEN_2022, VENUE, activeBin, binAmounts, checkHeld, quoteDepth}
  from './price.mjs';

const MIN_PRICE = 10_000n;
const MAX_PRICE = 1_000_000_000_000n;
const WORD = 1n << 64n;

const u64 = (data, at) => data.readBigUInt64LE(at);
const u128 = (data, at) => u64(data, at) + (u64(data, at + 8) << 64n);
const key = (data, at) => unpack('key', data, at);
const pairOf = pool => MINTS[pool.venue].map(at => key(pool.data, at));

/** A pool that gives no price, with the plain reason. */
class Unusable extends Error {}
const refuse = reason => { throw new Unusable(reason); };

/**
 * Whether the program takes these pools `{venue, data}` as one source: alone a pool against USDC, or with `hop` a pool
 * against wSOL and a wSOL / USDC pool. Neither USDC nor, through a hop, wSOL is priced by way of itself, and beside a
 * PumpSwap pool the other one is a Whirlpool.
 */
export function routeAllowed(first, hop) {
  const {usdc, wsol} = QUOTE_MINTS;
  const against = (pool, quote) => {
    const mints = pairOf(pool);
    return mints.includes(quote) ? mints.find(mint => mint !== quote) : undefined;
  };
  if (!hop) return against(first, usdc) !== undefined;
  const base = against(first, wsol);
  const pumpFits = (one, other) => one.venue !== VENUE.pumpSwap || other.venue === VENUE.whirlpool;
  return base !== undefined && base !== usdc && against(hop, wsol) === usdc && pumpFits(first, hop) && pumpFits(hop, first);
}

/** The zero bits above the highest one of a word that is not 0. */
const lead = x => BigInt(64 - x.toString(2).length);
/** The 64 bits of `top * 2^64 + low` from its highest one on. */
const leading = (top, low) => (((top << 64n) | low) >> (64n - lead(top))) & (WORD - 1n);

/** The two words `[first, second]` whose ratio `second / first` is `m / 2^e`, rounded as `Concentrated.ratioOf` does. */
function ratioOf(m, e) {
  const below = e >= 64n;
  const x = below ? 126n - e : e;
  const cut = x < 10n ? x : 10n;
  const power = 1n << (x - cut);
  const side = below ? (1n << 63n) * ((1n << 63n) - 1n) / m - 13n : m;
  const other = side >> cut;
  return below ? [other, power] : [power, other];
}

/** From a square-root price with 64 binary places. */
function ratioOfRoot(root) {
  if (root < 1n << 32n || root >= 1n << 96n) refuse('the pool\'s price is outside the range that is read');
  const big = root >= WORD;
  const top = big ? root >> 64n : root;
  const s = leading(top, big ? root & (WORD - 1n) : 0n);
  const z = lead(top);
  return ratioOf((s * s) >> 64n, big ? z + z - 64n : z + z + 64n);
}

/** From a bin's price with 64 binary places. */
function ratioOfBin(price) {
  if (price < 2n) refuse('the active bin has no price');
  const big = price >= WORD;
  const top = big ? price >> 64n : price;
  const z = lead(top);
  return ratioOf(leading(top, big ? price & (WORD - 1n) : 0n), big ? z : z + 64n);
}

/** What the vaults hold less what is owed out of each, refused where nothing is left. */
function net(pool, owed) {
  return pool.vaults.map((vault, side) => {
    const left = owed[side].reduce((amount, at) => amount - u64(pool.data, at), u64(vault.data, 64));
    return left > 0n ? left : refuse('a side of the pool is empty');
  });
}

/** The sides of a pool that stores the root of its price, which gives none without active liquidity. */
function storedRoot({venue, data}) {
  if (u128(data, STORED_ROOT[venue].liquidity) === 0n) refuse('the pool has no active liquidity');
  return ratioOfRoot(u128(data, STORED_ROOT[venue].root));
}

/** The two sides of a pool whose ratio is its price, in the pool's order of its tokens. */
const SIDES = {
  [VENUE.raydiumV4](pool, {time}) {
    const status = u64(pool.data, 0);
    if (status !== 6n && !(status === 7n && time >= u64(pool.data, 224))) refuse('the pool is closed for swaps');
    return net(pool, [[192], [200]]);
  },
  [VENUE.raydiumCpmm](pool, {time}) {
    if (pool.data[329] & 4 || time < u64(pool.data, 373)) refuse('the pool is closed for swaps');
    return net(pool, [[341, 357, 397], [349, 365, 405]]);
  },
  [VENUE.raydiumClmm](pool, {time}) {
    if (pool.data[389] & 16 || time <= u64(pool.data, 1080)) refuse('the pool is closed for swaps');
    return storedRoot(pool);
  },
  [VENUE.whirlpool](pool, {time}) {
    const {oracle} = pool;
    if (oracle && pool.data.readUInt16LE(41) !== pool.data.readUInt16LE(43) && u64(oracle.data, 40) > time) {
      refuse('the pool is not open yet');
    }
    return storedRoot(pool);
  },
  [VENUE.pumpSwap](pool, {config}) {
    if (config?.address !== PUMPSWAP_CONFIG) refuse('PumpSwap\'s configuration was not read');
    if (config.data[56] & 0x18) refuse('PumpSwap has stopped buying or selling');
    const [base, vault] = pool.vaults.map(account => u64(account.data, 64));
    const owed = u64(pool.data, 271);
    const creator = u64(pool.data, 279);
    if (base === 0n || vault <= owed || vault - owed <= creator) refuse('a side of the pool is empty');
    const held = vault - owed - creator;
    // the virtual quote amount is signed, of 128 bits
    const virtual = BigInt.asIntN(128, u128(pool.data, 245));
    const boost = virtual + owed + creator;
    if (boost < 0n) refuse('the virtual amount puts the quote below 0');
    if (held + boost >= WORD) refuse('the virtual amount is too large');
    return [base, held + boost];
  },
  [VENUE.meteoraDlmm](pool, {time, slot}) {
    if (pool.data[82] !== 0) refuse('the pool is closed for swaps');
    if (u64(pool.data, 816) > (pool.data[86] === 0 ? slot : time)) refuse('the pool is not open yet');
    const {offset} = activeBin(pool.data);
    if ([true, false].every(first => binAmounts(pool.data, pool.bins.data, offset, first) === 0n)) {
      refuse('the active bin is empty');
    }
    return ratioOfBin(u128(pool.bins.data, 56 + offset * 144 + 16));
  },
};

/** The sides and the quote depth of one pool, whose quote is `quote`. */
function read(pool, quote, around) {
  const held = STORED_ROOT[pool.venue] ? [] : pool.venue === VENUE.meteoraDlmm ? [pool.bins] : pool.vaults;
  if (!held || held.some(account => !account)) refuse('not every account of the pool was read');
  const quoteFirst = pairOf(pool)[0] === quote;
  let depth;
  try {
    checkHeld(pool, held);
    const sides = SIDES[pool.venue](pool, around);
    depth = quoteDepth(pool, quoteFirst, held);
    return {quote: sides[quoteFirst ? 0 : 1], other: sides[quoteFirst ? 1 : 0], depth};
  } catch (error) {
    if (error instanceof Unusable) throw error;
    return refuse(error.message);
  }
}

/** The mint's `PermanentDelegate`, or more entries than the program reads: no price from vaults then. */
function checkDelegate(data) {
  let at = 166;
  for (let entry = 0; entry <= 8; entry++) {
    if (at > data.length - 4) return;
    const type = data.readUInt16LE(at);
    if (type === 0) return;
    if (type === 12) refuse('the token has a permanent delegate, who could take it out of the pool');
    if (entry === 8) refuse('the token has more extensions than are read');
    at += 4 + data.readUInt16LE(at + 2);
  }
}

/** The base mint as `Init` asks it, for the pool that holds the base. Gives its decimals. */
function decimalsOfBase(mint, pool) {
  const long = mint.data.length > 165 && mint.data[165] === 1;
  const classic = mint.owner === TOKEN_PROGRAM && mint.data.length === 82;
  const extended = mint.owner === TOKEN_2022 && pool.venue !== VENUE.raydiumV4 && (mint.data.length === 82 || long);
  if (!(classic || extended) || mint.data[45] !== 1) refuse('the token\'s mint is not one that this exchange is read with');
  const side = pairOf(pool).indexOf(mint.address);
  if (pool.venue === VENUE.raydiumCpmm || pool.venue === VENUE.pumpSwap) checkDelegate(mint.data);
  if (pool.venue === VENUE.raydiumCpmm && mint.owner !== key(pool.data, 232 + 32 * side)) {
    refuse('the token is not of the token program that the pool names');
  }
  const decimals = mint.data[44];
  const named = pool.venue === VENUE.raydiumV4 ? Number(u64(pool.data, 32 + 8 * side))
    : pool.venue === VENUE.raydiumCpmm ? pool.data[331 + side] : decimals;
  if (named !== decimals) refuse('the pool names other decimals than the token has');
  return decimals;
}

/**
 * The price of `baseMint` in USDC millionths per `10^unit` whole tokens, the very number that a look of the program
 * stores for these pools, and the depth of each pool in raw units of its quote (`quoteDepth`).
 *
 * All accounts are of one read. `baseMint`, `config` and the accounts of a pool are `{address, owner, data}`. `pool` and
 * `hop` are `{address, venue, owner, data}` with `vaults` (the two, for a pool with reserves), `bins` (the bin array of a
 * DLMM pool) and, only to know whether a new price account can be opened, `oracle` (of a Whirlpool with adaptive fees).
 * `config` is PumpSwap's, for one of its pools. `time` and `slot` are the cluster's at that read.
 *
 * Gives `{price, depth, hopDepth, reason: null}`, or `{price: null, reason}` where the program would take no price. A
 * least depth of a price account is not looked at here: compare it with the depths.
 */
export function poolPrice({baseMint, pool, hop, config, unit, time, slot}) {
  try {
    if (!routeAllowed(pool, hop)) refuse('these pools are no route to a USDC price');
    const quote = hop ? QUOTE_MINTS.wsol : QUOTE_MINTS.usdc;
    if (!pairOf(pool).includes(baseMint.address) || baseMint.address === quote) {
      refuse('the pool does not hold this token against its quote');
    }
    const around = {config, time: BigInt(time), slot: BigInt(slot)};
    const first = read(pool, quote, around);
    const second = hop && read(hop, QUOTE_MINTS.usdc, around);
    const exponent = decimalsOfBase(baseMint, pool) + unit;
    if (!(unit >= -9 && unit <= 18 && exponent >= 0 && exponent <= 19)) refuse('the unit does not fit the token');
    let price = first.quote * 10n ** BigInt(exponent) / first.other;
    if (second) {
      if (price >= WORD) refuse('the price is outside the range that is published');
      price = price * second.quote / second.other;
    }
    if (price < MIN_PRICE || price > MAX_PRICE) refuse('the price is outside the range that is published: another unit');
    return {price, depth: first.depth, hopDepth: second?.depth, reason: null};
  } catch (error) {
    if (!(error instanceof Unusable)) throw error;
    return {price: null, reason: error.message};
  }
}
