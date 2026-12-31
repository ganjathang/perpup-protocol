// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Instructions of the pool price program. Data and account lists as `sources/price/PerpUpG0004/Price/Program.lean`
// states them.
import {COMPUTE_BUDGET_PROGRAM, TOKEN_PROGRAM} from '../addresses.mjs';
import {findProgramAddress, keyBytes} from '../../../../../client/lib/solana.mjs';
import {pack, unpack} from '../bytes.mjs';
import {payer, readonly, writable} from './metas.mjs';
import {ADDRESSES} from './price-cluster.mjs';

export const PRICE_OP = {init: 0, initHop: 1, refresh: 2, refreshHop: 3, initPyth: 4, refreshPyth: 5};
/** The venue of a pool, as the price account keeps it at 233 and 234. */
export const VENUE = {raydiumV4: 0, raydiumCpmm: 1, whirlpool: 2, pumpSwap: 3, meteoraDlmm: 4, raydiumClmm: 5,
  meteoraDamm: 6};
export const PUMPSWAP_CONFIG = ADDRESSES.pumpSwapConfig;
export const WHIRLPOOL_PROGRAM = ADDRESSES.whirlpool;
export const DLMM_PROGRAM = ADDRESSES.meteoraDlmm;
/** Where each venue's pool names its two vaults and its LP mint, `null` for a venue without one; "coin" and "pc" are the
 * pool's two tokens in its order. */
const POOL = {
  [VENUE.raydiumV4]: {size: 752, coinVault: 336, pcVault: 368, lpMint: 464},
  [VENUE.raydiumCpmm]: {size: 637, coinVault: 72, pcVault: 104, lpMint: 136},
  [VENUE.whirlpool]: {size: 653, coinVault: 133, pcVault: 213, lpMint: null},
  // anybody can extend a PumpSwap pool, so a longer one is one too
  [VENUE.pumpSwap]: {atLeast: 287, coinVault: 139, pcVault: 171, lpMint: 107},
  // the program does not read the reserves of a DLMM pool; its fourth place is a bin array, below
  [VENUE.meteoraDlmm]: {size: 904, coinVault: 152, pcVault: 184, lpMint: null},
  [VENUE.raydiumClmm]: {size: 1544, coinVault: 137, pcVault: 169, lpMint: null},
  [VENUE.meteoraDamm]: {size: 1112, coinVault: 232, pcVault: 264, lpMint: null},
};
/** Where a pool that stores its price keeps the active liquidity and the root, each of 128 bits. Its depth comes from
 * the pool alone, and its fourth place is not read by a look. */
export const STORED_ROOT = {[VENUE.whirlpool]: {liquidity: 49, root: 65}, [VENUE.raydiumClmm]: {liquidity: 237, root: 253},
  [VENUE.meteoraDamm]: {liquidity: 360, root: 456}};

export const TOKEN_2022 = ADDRESSES.token2022Program;
/** The program that owns a venue's pools, and the first eight bytes of one; a Raydium AMM v4 pool has none. */
const IDENTITY = {
  [VENUE.raydiumV4]: {owner: ADDRESSES.raydiumV4},
  [VENUE.raydiumCpmm]: {owner: ADDRESSES.raydiumCpmm, discriminator: 'f7ede3f5d7c3de46'},
  [VENUE.whirlpool]: {owner: WHIRLPOOL_PROGRAM, discriminator: '3f95d10ce1806309'},
  [VENUE.pumpSwap]: {owner: ADDRESSES.pumpSwap, discriminator: 'f19a6d0411b16dbc'},
  [VENUE.meteoraDlmm]: {owner: DLMM_PROGRAM, discriminator: '210b3162b565b10d'},
  // the account's name, and so its first bytes, are those of a CPMM pool: the owner tells them apart
  [VENUE.raydiumClmm]: {owner: ADDRESSES.raydiumClmm, discriminator: 'f7ede3f5d7c3de46'},
  // likewise, the first bytes of a DAMM v2 pool are those of a PumpSwap pool
  [VENUE.meteoraDamm]: {owner: ADDRESSES.meteoraDamm, discriminator: 'f19a6d0411b16dbc'},
};
const BIN_ARRAY = {size: 10136, discriminator: '5c8e5cdc059446b5'};

/** Where the active bin of a DLMM pool stands: the index of its array of 70 bins and its place in it. */
export function activeBin(data) {
  const id = data.readInt32LE(76);
  const index = Math.floor(id / 70);
  return {index: BigInt(index), offset: id - index * 70};
}

/** The bin array of the pool's active bin, the program's account of this pool and index. A pool whose price has moved to
 * another array takes it from then on: a look is built from the pool as it stands. */
export function binArrayAddress({address, data}) {
  const index = Buffer.alloc(8);
  index.writeBigInt64LE(activeBin(data).index);
  return findProgramAddress([Buffer.from('bin_array'), keyBytes(address), index], DLMM_PROGRAM).address;
}

/** The accounts of one pool `{address, venue, data}` in the order the program takes them, or null when the data is no
 * pool of the venue. */
export function poolAccounts({address, venue, data}) {
  const layout = POOL[venue];
  if (!layout || (layout.atLeast ? data.length < layout.atLeast : data.length !== layout.size)) return null;
  const places = [address, ...[layout.coinVault, layout.pcVault, layout.lpMint]
    .map(at => at === null ? null : unpack('key', data, at))];
  if (venue === VENUE.meteoraDlmm) places[3] = binArrayAddress({address, data});
  return places;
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

const starts = (data, discriminator) => !discriminator || data.subarray(0, 8).toString('hex') === discriminator;

/** Throws unless the pool is its venue's and each account that the depth is read from is the one of this pool, as the
 * program asks: nothing is computed from an account that a look would refuse for what it is. */
export function checkHeld(pool, held) {
  const {address, venue, owner, data} = pool;
  const identity = IDENTITY[venue];
  if (!identity || owner !== identity.owner || !poolAccounts(pool) || !starts(data, identity.discriminator)) {
    throw new Error(`${address} is no pool of venue ${venue}`);
  }
  const wrong = what => { throw new Error(`${what} is not that of the pool ${address}`); };
  if (venue === VENUE.meteoraDlmm) {
    const [array] = held;
    if (array.owner !== DLMM_PROGRAM || array.data.length !== BIN_ARRAY.size
      || !starts(array.data, BIN_ARRAY.discriminator) || unpack('key', array.data, 24) !== address) {
      wrong('the bin array');
    }
    if (array.data.readBigInt64LE(8) !== activeBin(data).index) {
      throw new Error('the bin array is not that of the active bin');
    }
    return;
  }
  if (!STORED_ROOT[venue]) checkVaults(pool, held);
}

/** Throws unless these are the pool's own two vaults, as the program asks of every pool but a DLMM pool, whose depth is
 * not read from them and whose vaults it does not look at. */
export function checkVaults(pool, vaults) {
  const {address, venue, data} = pool;
  const wrong = what => { throw new Error(`${what} is not that of the pool ${address}`); };
  if (vaults.length !== 2) throw new Error(`give the two vaults of the pool ${address}`);
  for (const [side, vault] of vaults.entries()) {
    const long = vault.owner === TOKEN_2022 && vault.data.length > 165 && vault.data[165] === 2;
    if (vault.address !== poolAccounts(pool)[side + 1]
      || !(vault.owner === TOKEN_PROGRAM || (vault.owner === TOKEN_2022 && venue !== VENUE.raydiumV4))
      || (venue === VENUE.raydiumCpmm && vault.owner !== unpack('key', data, 232 + 32 * side))
      || !(vault.data.length === 165 || long) || vault.data[108] !== 1
      || unpack('key', vault.data, 0) !== unpack('key', data, MINTS[venue][side])) {
      wrong(side ? 'the second vault' : 'the first vault');
    }
  }
}

/** Where each venue's LP mint is asked for and the program it is of; no other venue has one that is read. */
const LP_PROGRAM = {[VENUE.raydiumV4]: TOKEN_PROGRAM, [VENUE.raydiumCpmm]: TOKEN_PROGRAM, [VENUE.pumpSwap]: TOKEN_2022};

/** Throws unless this is the LP mint that the pool names, initialized and of the program that the pool's venue makes
 * them with. A venue without an LP mint that a look reads takes none. */
export function checkLpMint({address, venue, data}, lpMint) {
  if (!LP_PROGRAM[venue]) return;
  if (lpMint?.address !== unpack('key', data, POOL[venue].lpMint) || lpMint.owner !== LP_PROGRAM[venue]
    || lpMint.data.length !== 82 || lpMint.data[45] !== 1) {
    throw new Error(`the LP mint is not that of the pool ${address}`);
  }
}

/** What the bin in `place` of the array holds of the first token, or else of the second, for a swap: its liquidity and, in
 * a pool that takes limit orders, those of that side that are open or filled and still there. */
export function binAmounts(pool, array, place, first) {
  const at = 56 + place * 144;
  const kind = pool[35];
  const orders = kind === 2 || (kind === 0 && [264, 408].every(from => pool.subarray(from, from + 32).every(b => !b)));
  const waiting = orders && (array[at + 140] > 0) === first
    ? array.readBigUInt64LE(at + 112) + array.readBigUInt64LE(at + 128) : 0n;
  return array.readBigUInt64LE(at + (first ? 0 : 8)) + waiting;
}

/** The liquidity, the root and the two ends of the range of a DAMM v2 pool, each of 128 bits. */
const rangeOf = data => [360, 456, 424, 440].map(at => data.readBigUInt64LE(at) + (data.readBigUInt64LE(at + 8) << 64n));

/** What can be sold out of the one range of a DAMM v2 pool from its present root, which has to stand inside it: of token A
 * and of token B in raw units, rounded down, as Meteora's SDK calculates them. */
export function rangeAmounts(data) {
  const [liquidity, root, low, high] = rangeOf(data);
  return [liquidity * (high - root) / (root * high), liquidity * (root - low) >> 128n];
}

/** `widened` of the program: the number of bits of a value and its leading 64. */
function wide(value) {
  const length = value.toString(2).length;
  return {length, top: length >= 64 ? value >> BigInt(length - 64) : value << BigInt(64 - length)};
}

/** The largest number of one word. A figure of one bit is `2^63` at most. */
const LARGEST = (1n << 64n) - 1n;

/** The power of two that the program takes for a quotient of `x * 2^over` by `y * 2^under` (`quotientDepth`): never above
 * it, 0 below 1, `2^63` at most. */
function powerBelow(x, y, over, under) {
  const [a, b] = [wide(x), wide(y)];
  const exponent = a.length + over - (b.length + under + (a.top < b.top ? 1 : 0));
  return exponent < 0 ? 0n : 1n << BigInt(Math.min(exponent, 63));
}

/** The two figures that the program compares for the one range of a DAMM v2 pool (`rangeDepths`), of token A and of token
 * B: each from the leading 64 bits of each number, never above the amount and at times half of the power of two below
 * it. Both are 0 where the root does not stand inside the range. */
export function rangeFigures(data) {
  const [liquidity, root, low, high] = rangeOf(data);
  if (liquidity === 0n || root <= low || root >= high) return [0n, 0n];
  const [l, s, m, down, up] = [liquidity, root, high, root - low, high - root].map(wide);
  return [powerBelow((l.top * up.top >> 64n) >> 1n, ((s.top * m.top >> 64n) >> 1n) + 3n, l.length + up.length,
    s.length + m.length), powerBelow(l.top * down.top >> 64n, 1n, l.length + down.length, 192)];
}

/**
 * The quote that stands at a pool's price now, in raw units: what a pool with reserves holds of the quote for itself,
 * what the active liquidity of a Whirlpool or a CLMM pool gives at the current price, never its vaults, the amount that a
 * compounding DAMM v2 pool keeps of it, what can be sold out of the one range of another (`rangeAmounts`), and what the
 * active bin of a DLMM pool and its neighbour on the quote's side hold of it. It is not what it costs to move the price,
 * and it can be withdrawn. To compare with a least depth take `quoteDepth`, not this: the program compares a figure that
 * can be lower. `quoteFirst` says that the quote is the pool's first token. `pool` is `{address, venue, owner, data}` and
 * `held` the accounts that the depth is read from, `depthAccounts`, each `{address, owner, data}`; an account that is not
 * this pool's is refused.
 */
export function quoteAmount(pool, quoteFirst, held) {
  checkHeld(pool, held);
  const {venue, data} = pool;
  const word = at => data.readBigUInt64LE(at);
  if (venue === VENUE.meteoraDamm) {
    if (data[484] === 2) return word(quoteFirst ? 680 : 688);
    const amount = rangeAmounts(data)[quoteFirst ? 0 : 1];
    return amount > 0n ? amount : 0n;
  }
  if (STORED_ROOT[venue]) {
    const at = STORED_ROOT[venue];
    const liquidity = word(at.liquidity) + (word(at.liquidity + 8) << 64n);
    const root = word(at.root) + (word(at.root + 8) << 64n);
    return quoteFirst ? (liquidity << 64n) / root : (liquidity * root) >> 64n;
  }
  if (venue === VENUE.meteoraDlmm) {
    const [{data: array}] = held;
    const {offset} = activeBin(data);
    // the side above holds the first token, the side below the second, and the neighbour only within this array
    const amountAt = place => binAmounts(data, array, place, quoteFirst);
    const next = quoteFirst ? offset + 1 : offset - 1;
    const sum = amountAt(offset) + (next >= 0 && next < 70 ? amountAt(next) : 0n);
    return sum < LARGEST ? sum : LARGEST;
  }
  const amount = held[quoteFirst ? 0 : 1].data.readBigUInt64LE(64);
  if (venue === VENUE.raydiumV4) return amount - word(quoteFirst ? 192 : 200);
  if (venue === VENUE.raydiumCpmm) {
    const owed = quoteFirst ? [341, 357, 397] : [349, 365, 405];
    return owed.reduce((left, at) => left - word(at), amount);
  }
  if (venue === VENUE.pumpSwap) return quoteFirst ? amount : amount - word(271) - word(279);
  throw new Error(`no venue ${venue}`);
}

/**
 * The depth that the program compares with a least depth, `quoteAmount` measured as it measures it: a minimum of `2^k` is
 * met exactly where this is at least `2^k`. It is the amount itself for a pool with reserves, a DLMM pool, a compounding
 * DAMM v2 pool and the second token of a Whirlpool or a CLMM pool; a power of two not above the amount for the first
 * token of those and for the one range of a DAMM v2 pool (`rangeFigures`). One word at most.
 */
export function quoteDepth(pool, quoteFirst, held) {
  checkHeld(pool, held);
  const {venue, data} = pool;
  if (venue === VENUE.meteoraDamm && data[484] !== 2) return rangeFigures(data)[quoteFirst ? 0 : 1];
  const amount = quoteAmount(pool, quoteFirst, held);
  if (STORED_ROOT[venue] && venue !== VENUE.meteoraDamm && quoteFirst) {
    // the length of the quotient gives its power of two exactly
    return amount === 0n ? 0n : 1n << BigInt(Math.min(amount.toString(2).length - 1, 63));
  }
  return amount < LARGEST ? amount : LARGEST;
}

/** Where each venue's pool names its two tokens' mints, in its order. */
export const MINTS = {[VENUE.raydiumV4]: [400, 432], [VENUE.raydiumCpmm]: [168, 200], [VENUE.whirlpool]: [101, 181],
  [VENUE.pumpSwap]: [43, 75], [VENUE.meteoraDlmm]: [88, 120], [VENUE.raydiumClmm]: [73, 105],
  [VENUE.meteoraDamm]: [168, 200]};
/** The quote mints that the program compiles in. */
export const QUOTE_MINTS = {usdc: ADDRESSES.usdc, wsol: ADDRESSES.wsol};

/** Why a pool price is not to be used beside `collateral`, the mint that Core holds for the market (`site.quoteMint`), or
 * null: a price is in the quote of this cluster's build (`sources/clusters.json`), and no other collateral is. */
export const collateralRefusal = collateral => (collateral === undefined || collateral === QUOTE_MINTS.usdc ? null
  : `the collateral is ${collateral}, and the pool prices of this cluster's build are in ${QUOTE_MINTS.usdc}`);

/** The accounts beside the pool whose data its depth is read from: the two vaults of a pool with reserves, the bin array
 * of a DLMM pool, none where the pool stores its price (`STORED_ROOT`). */
export function depthAccounts(pool) {
  if (STORED_ROOT[pool.venue]) return [];
  return poolAccounts(pool).slice(...(pool.venue === VENUE.meteoraDlmm ? [3, 4] : [1, 3]));
}

/** The wSOL / USDC pools that `InitHop` takes as its second pool on this cluster, by exchange (`Ids.lean`). A cluster may
 * list none: only a pool against USDC, or Pyth, opens a price account there. */
export const HOP_POOLS = Object.fromEntries(Object.entries(ADDRESSES.hop).filter(([, pool]) => pool !== null)
  .map(([name, pool]) => [VENUE[name], pool]));

/**
 * Why the program does not take these pools `{address, venue, data}` as one source, or null where it does: alone a pool
 * against USDC; with `hop` a pool against wSOL and then one of the listed wSOL / USDC pools. Neither USDC nor wSOL is
 * priced by way of itself, and a PumpSwap pool goes with a Whirlpool only.
 */
export function routeRefusal(pool, hop) {
  const {usdc, wsol} = QUOTE_MINTS;
  const against = (of, quote) => {
    const mints = MINTS[of.venue].map(at => unpack('key', of.data, at));
    return mints.includes(quote) ? mints.find(mint => mint !== quote) : undefined;
  };
  if (!hop) return against(pool, usdc) === undefined ? 'a pool alone has to be against USDC' : null;
  if (HOP_POOLS[hop.venue] !== hop.address) {
    const listed = Object.values(HOP_POOLS).join(', ') || 'none on this cluster';
    return `the second pool is none of the listed wSOL / USDC pools (${listed})`;
  }
  const base = against(pool, wsol);
  if (base === undefined || base === usdc) return 'the first pool of a hop has to be against wSOL, and not the SOL / USDC pair';
  if (against(hop, wsol) !== usdc) return 'the second pool is no wSOL / USDC pool';
  if (pool.venue === VENUE.pumpSwap && hop.venue !== VENUE.whirlpool) return 'a PumpSwap pool goes with a Whirlpool only';
  return null;
}

/** Why `pool` does not hold `coin` beside the quote that its place asks for, wSOL with a second pool, else USDC. */
function pairRefusal(pool, hop, coin) {
  const mints = MINTS[pool.venue].map(at => unpack('key', pool.data, at));
  const quote = hop ? QUOTE_MINTS.wsol : QUOTE_MINTS.usdc;
  return coin !== quote && mints.includes(coin) ? null : `the pool is one of ${mints.join(' and ')}, not of the coin ${coin}`;
}

/**
 * `Init` of one pool against USDC, or with `hop` (wSOL / USDC) `InitHop`. `price` is a new account of 304 bytes owned
 * by the program, and signs. `baseMint` is the coin, one of the pool's two mints. `sampling` is fixed for good. No least depth is set: the program takes 0 only. With
 * `collateral`, Core's stored collateral mint, another mint than the cluster's quote is refused.
 */
export function initPrice({priceProgram, price, pool, hop, baseMint, unit, sampling, collateral}) {
  // the accounts first: data that are no pool of the venue name no mints
  const places = sources(priceProgram, pool, hop, true);
  const refused = collateralRefusal(collateral) ?? routeRefusal(pool, hop) ?? pairRefusal(pool, hop, baseMint);
  if (refused) throw new Error(refused);
  return {
    programId: priceProgram,
    keys: [payer(price), ...places, readonly(baseMint)],
    data: pack(['u8', hop ? PRICE_OP.initHop : PRICE_OP.init], ['i8', unit], ['u8', pool.venue], ['u8', hop?.venue ?? 0],
      ['bytes:4', [0, 0, 0, 0]],
      ...['restSlots', 'restSeconds', 'gapSlots', 'capBps', 'nMin', 'nInit', 'confFloorBps', 'confCapBps']
        .map(name => ['u16', sampling[name]])),
  };
}

/** `Refresh` of one pool, or with `hop` `RefreshHop`. Anyone may send it. */
export const refreshPrice = ({priceProgram, price, pool, hop}) => ({
  programId: priceProgram,
  keys: [writable(price), ...sources(priceProgram, pool, hop)],
  data: pack(['u8', hop ? PRICE_OP.refreshHop : PRICE_OP.refresh]),
});

export const refreshPyth = ({priceProgram, price, source}) =>
  ({programId: priceProgram, keys: [writable(price), readonly(source)], data: pack(['u8', PRICE_OP.refreshPyth])});

// Meteora DAMM v2's swap fee, as its SDK computes it (`MeteoraAg/damm-v2-sdk`, `math/poolFees`).
const DAMM = {cliff: 8, mode: 16, periods: 22, frequency: 24, linearReduction: 32, priceStep: 24, expiration: 28, capReduction: 32,
  dynamic: 56, control: 68, binStep: 72, volatility: 120, initRoot: 152, root: 456, activation: 472, clockType: 480, version: 486};
/** The fee's denominator, the most that a pool of each fee version takes of it, and the volatility term's scale. */
const DAMM_WHOLE = 1_000_000_000n;
const DAMM_MOST = [500_000_000n, 990_000_000n];
const DAMM_SCALE = 100_000_000_000n;
const Q64 = 1n << 64n;

/** `(1 - r / 10,000)^n` with 64 binary places, by the SDK's squaring, each product cut. */
function decayed(reduction, n) {
  let factor = Q64 - (reduction << 64n) / 10_000n;
  let result = Q64;
  for (let left = n; left > 0n; left >>= 1n) {
    if (left & 1n) result = result * factor >> 64n;
    factor = factor * factor >> 64n;
  }
  return result;
}

/**
 * The fee that the pool takes of a swap at this `time` (seconds) and `slot`, in basis points: the base fee of its schedule
 * and the volatility term as the account holds it, up to the version's most. Null for a pool of another venue, whose fee
 * stands in accounts that this client does not read, and for a schedule that it does not know.
 */
export function swapFee({venue, data}, {time, slot}) {
  if (venue !== VENUE.meteoraDamm) return null;
  const u = (at, size) => {
    let value = 0n;
    for (let i = size - 1; i >= 0; i--) value = value << 8n | BigInt(data[at + i]);
    return value;
  };
  const [cliff, mode, periods] = [u(DAMM.cliff, 8), Number(data[DAMM.mode]), u(DAMM.periods, 2)];
  const activation = u(DAMM.activation, 8);
  const now = data[DAMM.clockType] === 0 ? slot : time;
  const least = (a, b) => (a < b ? a : b);
  let base = cliff;
  // 0 and 1 go by time, 3 and 4 by the pool's price; 2, a retired form, stays at its cliff
  if (mode === 0 || mode === 1) {
    const frequency = u(DAMM.frequency, 8);
    if (frequency !== 0n) {
      const passed = now < activation ? periods : least((now - activation) / frequency, periods);
      const reduction = u(DAMM.linearReduction, 8);
      base = mode === 0 ? cliff - passed * reduction : cliff * decayed(reduction, passed) >> 64n;
    }
  } else if (mode === 3 || mode === 4) {
    const [root, initial] = [u(DAMM.root, 16), u(DAMM.initRoot, 16)];
    const over = now < activation || now > activation + u(DAMM.expiration, 4);
    const risen = over || root <= initial ? 0n : (root - initial) * 10_000n / initial / u(DAMM.priceStep, 4);
    const passed = over ? periods : least(risen, periods);
    const reduction = u(DAMM.capReduction, 8);
    base = mode === 3 ? cliff - passed * reduction : cliff * decayed(reduction, passed) >> 64n;
  } else if (mode !== 2) {
    return null;
  }
  const most = DAMM_MOST[data[DAMM.version]];
  if (most === undefined) return null;
  const moved = data[DAMM.dynamic] === 0 ? 0n
    : (u(DAMM.control, 4) * (u(DAMM.volatility, 16) * u(DAMM.binStep, 2)) ** 2n + DAMM_SCALE - 1n) / DAMM_SCALE;
  return Number(least(base + moved, most)) / Number(DAMM_WHOLE / 10_000n);
}
