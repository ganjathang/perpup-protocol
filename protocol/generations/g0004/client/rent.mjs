// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What a transaction has the wallet fund for new accounts. The rent is read from the node once; the pool's instructions
// carry it, and what they carry is what is shown and checked.

/** Lamports of rent per byte that need no word of the holder. */
export const USUAL_RENT_RATE = 2_575n;

export async function rentTerms(node) {
  const base = await node.rent(0);
  return {base, perByte: await node.rent(1) - base};
}
export const encodedRent = ({base, perByte}, size) => base + perByte * BigInt(size);

/**
 * The lamports for each of `accounts`: those that the packet names in `lamports`, and those of the token program's
 * accounts from `terms`. Each is held against what the node says for its size. `maxRent` is the most lamports in all,
 * and has to be named above the usual rate.
 */
export async function fundingOf(node, terms, accounts, maxRent) {
  if (!accounts.length) return [];
  const funding = [];
  let high = 0n;
  for (const {for: what, size, lamports = encodedRent(terms, size)} of accounts) {
    const said = await node.rent(size);
    if (lamports !== said) {
      throw new Error(`the rent of the node does not add up: ${lamports} lamports would be funded for ${what} (${size} bytes), it names ${said}`);
    }
    const rate = lamports / (128n + BigInt(size));
    if (rate > high) high = rate;
    funding.push({for: what, lamports});
  }
  const total = funding.reduce((sum, {lamports}) => sum + lamports, 0n);
  if (maxRent !== undefined ? total > maxRent : high > USUAL_RENT_RATE) {
    const why = maxRent !== undefined ? `above the ${maxRent} of --max-rent` : `at ${high} lamports a byte, above ${USUAL_RENT_RATE}`;
    throw new Error(`this has the wallet fund ${total} lamports of rent, ${why}: accept it with --max-rent ${total}`);
  }
  return funding;
}
