// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Lots, which the released line alone has. The number of a new lot: a lot stands at an address of its pool, its holder and its number, in every lock epoch, so a
// number is taken from the request that reserves it until that lot is closed: by a collection, or by a request that ends
// without a locked part. Only the chain knows which are taken; a counter kept in a tab does not know the other tab.
const NUMBERS = 2 ** 32;

/** The Wrapper's refusal of a number that is taken, also when somebody reserved it after the read. Ask `freeLot` again then. */
export const LOT_TAKEN = 1436;

/** Where the search starts when nobody says: anywhere, so that two tabs that read the same state choose different numbers. */
const anywhere = () => globalThis.crypto.getRandomValues(new Uint32Array(1))[0];

/**
 * A lot number of this holder in this pool that no account has. `lots` are all lot records of the holder in the pool as
 * the chain lists them, reserved or locked, of any epoch; `requests` are the holder's requests there, in case they were
 * read later than the lots. The search runs upward from `from` and around.
 */
export function freeLot({lots, requests = [], from = anywhere()}) {
  if (!Number.isInteger(from) || from < 0 || from >= NUMBERS) throw new Error('a lot number is a whole number below 2^32');
  const taken = new Set([...lots.map(({number}) => number), ...requests.map(({lot}) => lot)]);
  for (let step = 0; step <= taken.size; step++) {
    const number = (from + step) % NUMBERS;
    if (!taken.has(number)) return number;
  }
  throw new Error('every lot number of this holder is taken');
}

/** A holder's part of a settled cohort. */
export const lotPayment = ({start, lock}, {shares, payment}) => payment * (start + lock) / shares - payment * start / shares;
