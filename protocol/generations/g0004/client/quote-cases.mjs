// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The cases that the harness runs through the compiled matcher and that `matcher.mjs` must answer the same way.
// `node quote-cases.mjs` prints them as JSON.
import {pathToFileURL} from 'node:url';
import {MAX_OI, MAX_PRICE, POS_SCALE, capacity, countedWindow, money, quote, workingSettings} from './matcher.mjs';

const U64_MAX = (1n << 64n) - 1n;
/** The slot of every case; `lookSlot` is counted against it. */
export const SLOT = 1_000n;

/** splitmix64, so that the cases are the same everywhere. */
function generator(seed) {
  let state = seed;
  const next = () => {
    state = (state + 0x9e3779b97f4a7c15n) & U64_MAX;
    let z = state;
    z = ((z ^ (z >> 30n)) * 0xbf58476d1ce4e5b9n) & U64_MAX;
    z = ((z ^ (z >> 27n)) * 0x94d049bb133111ebn) & U64_MAX;
    return z ^ (z >> 31n);
  };
  const below = n => next() % n;
  return {
    below,
    pick: list => list[Number(below(BigInt(list.length)))],
    chance: percent => below(100n) < BigInt(percent),
    /** Up to `most`, spread over all sizes. */
    scaled: most => { const bits = below(BigInt(most.toString(2).length) + 1n); return min(below((1n << bits) + 1n), most); },
  };
}
const min = (a, b) => (a < b ? a : b);

function randomCase(r) {
  const mark = r.chance(10) ? r.pick([1n, 2n, 9_999n, MAX_PRICE, MAX_PRICE - 1n]) : r.scaled(MAX_PRICE) + 1n;
  const funds = r.chance(10) ? r.pick([0n, 1n, U64_MAX]) : r.scaled(1n << 62n);
  const capital = r.chance(50) ? funds : funds / 3n;
  const totalLockedMm = funds === U64_MAX ? r.pick([0n, U64_MAX]) : funds - capital;
  const depth = r.chance(60) ? U64_MAX : r.scaled(1n << 62n);
  const booked = money({capital, totalLockedMm});
  const cap = capacity(booked, depth, mark);
  const halfSpread = r.chance(70) ? r.pick([20n, 38n, 0n, 1n]) : r.below(10_001n);
  const slope = r.chance(70) ? r.pick([800n, 200n]) : r.below(10_000n) + 1n;
  const skew = min(r.chance(70) ? r.pick([3n, 75n, 0n]) : r.below(10_001n), slope);
  const maxOi = r.chance(60) ? min(2n * cap, MAX_OI) : r.pick([MAX_OI, r.scaled(MAX_OI), 0n]);
  const baseCapacity = r.chance(50) && cap > 0n ? cap : r.pick([1n, 100n * POS_SCALE, MAX_OI, r.scaled(MAX_OI - 1n) + 1n]);
  // Positions and sizes around the capacity and the largest position, where the pieces of the price meet.
  const around = () => {
    const at = r.pick([0n, cap, maxOi, baseCapacity, cap / 2n, cap * 9n, r.scaled(MAX_OI)]);
    const near = at + r.below(5n) - 2n;
    return r.chance(50) ? (near > 0n ? near : 0n) : r.scaled(at + 1n);
  };
  const makerSide = r.pick([0n, 1n, 2n]);
  const makerContracts = makerSide === 0n ? 0n : r.chance(2) ? U64_MAX : min(around(), MAX_OI);
  const qty = r.chance(5) ? r.pick([U64_MAX, 1n, 0n]) : around() + (r.chance(50) ? 1n : 0n);
  const bandBps = r.chance(70) ? 1_667n : r.pick([0n, 1n, 21n, 23n, 200n, 10_000n, 10_001n, r.below(10_001n)]);
  // the last look: none, of this slot, or so many slots old, around the mark, far from it or no price
  const lookSlot = r.pick([0n, SLOT, SLOT - 1n, SLOT - 8n, SLOT - 9n, SLOT - 40n, SLOT - 41n, SLOT - 150n, SLOT - 151n]);
  const step = mark / 200n;
  const lookPrice = lookSlot === 0n ? 0n
    : r.pick([0n, mark, mark + step, mark - step, min(2n * mark, MAX_PRICE), r.scaled(MAX_PRICE)]);
  // the follower of that check: none, at the mark, near it, far from it or no price
  const follower = r.pick([0n, mark, mark, mark + step, mark - step, min(2n * mark, MAX_PRICE), r.scaled(MAX_PRICE), U64_MAX]);
  // the window of looks: each word none, at the mark, near it, far from it or no price
  const word = () => r.pick([0n, 0n, mark, mark + step, mark - step, min(2n * mark, MAX_PRICE), r.scaled(MAX_PRICE)]);
  const [high, low, priorHigh, priorLow] = [word(), word(), word(), word()];
  return {
    capital, totalLockedMm, depth, halfSpread, skew, slope, maxOi, baseCapacity,
    takerBuys: r.below(2n), oldPrice: r.chance(12) ? 1n : 0n, makerSide, qty, mark, bandBps, makerContracts, lookPrice, lookSlot, follower, high, low, priorHigh, priorLow,
  };
}

/** Settings at the limits, mark and money at theirs. */
function edgeCases() {
  const cases = [];
  const add = over => cases.push({
    capital: 1_500n * POS_SCALE, totalLockedMm: 0n, depth: U64_MAX, halfSpread: 20n, skew: 3n, slope: 200n,
    maxOi: 200n * POS_SCALE, baseCapacity: 100n * POS_SCALE, takerBuys: 1n, oldPrice: 0n, makerSide: 2n, qty: 1n, mark: POS_SCALE, bandBps: 1_667n,
    makerContracts: 0n, lookPrice: 0n, lookSlot: 0n, follower: 0n, high: 0n, low: 0n, priorHigh: 0n, priorLow: 0n, ...over,
  });
  const working = workingSettings({money: 1_500n * POS_SCALE, depth: U64_MAX, mark: POS_SCALE, maxOi: 200n * POS_SCALE});
  for (const takerBuys of [0n, 1n]) {
    const makerSide = takerBuys === 1n ? 2n : 1n; // the fill adds to the pool
    for (const mark of [1n, 5n, 6n, 10_000n, POS_SCALE, MAX_PRICE]) {
      for (const [capital, maxOi] of [[0n, MAX_OI], [1n, MAX_OI], [U64_MAX, MAX_OI], [U64_MAX, 0n]]) {
        add({takerBuys, makerSide, mark, capital, maxOi, qty: U64_MAX});
        add({takerBuys, makerSide, mark, capital, maxOi, qty: U64_MAX, halfSpread: 10_000n, skew: 10_000n, slope: 10_000n, bandBps: 10_000n});
        add({takerBuys, makerSide, mark, capital, maxOi, qty: 1n, makerContracts: maxOi > 0n ? maxOi - 1n : 0n});
      }
    }
    // the capacity 0 by the depth risk
    add({takerBuys, makerSide, depth: 0n, qty: 40n * POS_SCALE, maxOi: working.maxOi});
    // across the capacity and from beyond it
    for (const makerContracts of [0n, 90n, 100n, 101n, 199n].map(n => n * POS_SCALE)) {
      add({takerBuys, makerSide, makerContracts, qty: 110n * POS_SCALE});
    }
    add({takerBuys, makerSide, qty: MAX_OI, maxOi: MAX_OI, capital: 15n});
    // beyond the capacity, and below it a line that meets the ceiling inside a contract
    add({takerBuys, makerSide, qty: 1n, makerContracts: 9n, capital: 15n, baseCapacity: 1n, slope: 200n, maxOi: 1_000n});
    add({takerBuys, makerSide, qty: 3n, makerContracts: 4n, capital: 150n, skew: 7n, slope: 200n, bandBps: 24n, maxOi: 1_000n});
    for (const [capital, baseCapacity] of [[15n * POS_SCALE, 100n * POS_SCALE], [15n, MAX_OI], [1_500n * POS_SCALE, 7n]]) {
      add({takerBuys, makerSide, qty: 40n * POS_SCALE, capital, baseCapacity});
    }
  }
  // the last mark at which a fill that adds is quoted and one above it: a buy of 100 atoms of a capacity of 1,000 pays 20.15 bps
  const last = MAX_PRICE * 1_000_000n / 1_002_015n;
  for (const mark of [last, last + 1n]) {
    for (const takerBuys of [0n, 1n]) {
      add({takerBuys, makerSide: takerBuys === 1n ? 2n : 1n, mark, qty: 100n, slope: 800n,
        capital: (15n * mark * 1_000n + 999_999n) / 1_000_000n, baseCapacity: 1_000n, maxOi: 2_000n});
    }
  }
  // a fill that reduces, by the age of the last look and by where that look lies
  for (const takerBuys of [0n, 1n]) {
    const makerSide = takerBuys === 1n ? 1n : 2n;
    for (const lookSlot of [0n, SLOT, SLOT - 1n, SLOT - 150n, SLOT - 151n]) {
      for (const lookPrice of [0n, POS_SCALE - 5_000n, POS_SCALE, POS_SCALE + 5_000n, POS_SCALE - 500_000n, POS_SCALE + 500_000n]) {
        for (const oldPrice of [0n, 1n]) add({takerBuys, makerSide, makerContracts: 40n * POS_SCALE, qty: POS_SCALE, oldPrice, lookPrice, lookSlot});
      }
    }
  }
  // a fill that adds, by where the follower and the look of its slot lie
  for (const takerBuys of [0n, 1n]) {
    const makerSide = takerBuys === 1n ? 2n : 1n;
    for (const follower of [0n, POS_SCALE - 5_000n, POS_SCALE, POS_SCALE + 5_000n, POS_SCALE - 500_000n, POS_SCALE + 500_000n]) {
      for (const lookPrice of [0n, POS_SCALE - 5_000n, POS_SCALE + 5_000n, POS_SCALE - 500_000n, POS_SCALE + 500_000n]) {
        for (const lookSlot of [SLOT, SLOT - 1n]) add({takerBuys, makerSide, qty: POS_SCALE, follower, lookPrice, lookSlot});
      }
    }
  }
  // a fill that adds, by the window and by the age of the last look
  for (const takerBuys of [0n, 1n]) {
    const makerSide = takerBuys === 1n ? 2n : 1n;
    for (const lookSlot of [0n, SLOT, SLOT - 8n, SLOT - 9n, SLOT - 40n, SLOT - 41n]) {
      for (const far of [5_000n, 500_000n]) {
        const [high, low] = [POS_SCALE + far, POS_SCALE - far];
        add({takerBuys, makerSide, qty: POS_SCALE, lookSlot, high, low});
        add({takerBuys, makerSide, qty: POS_SCALE, lookSlot, priorHigh: high, priorLow: low});
      }
    }
  }
  return cases;
}

export function cases(count = 2_000, seed = 1n) {
  const r = generator(seed);
  const all = [...edgeCases(), ...Array.from({length: count}, () => randomCase(r))];
  return all.map(c => {
    const pool = {money: money(c), depth: c.depth, halfSpread: c.halfSpread, skew: c.skew, slope: c.slope, maxOi: c.maxOi,
      baseCapacity: c.baseCapacity};
    return {...c, slot: SLOT, expect: quote(pool, {...c, ...countedWindow(c, c.lookSlot, SLOT), slot: SLOT})};
  });
}

export const text = list => `[\n${list.map(c => JSON.stringify(c, (_, v) => (typeof v === 'bigint' ? String(v) : v))).join(',\n')}\n]\n`;

if (import.meta.url === pathToFileURL(process.argv[1] ?? '').href) process.stdout.write(text(cases()));
