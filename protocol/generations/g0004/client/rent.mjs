// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What a transaction has the wallet fund for new accounts. The pool's instructions carry the rent as a base and a rate
// per byte, taken from the node; each account that follows from them is held against what the node says for its size.

/** Lamports of rent per byte that need no word of the holder. */
export const USUAL_RENT_RATE = 2_575n;

export async function rentTerms(node) {
  const base = await node.rent(0);
  return {base, perByte: await node.rent(1) - base};
}
export const encodedRent = ({base, perByte}, size) => base + perByte * BigInt(size);

/**
 * The lamports for each of `accounts` ({for, size}), as the programs will count them. Above the usual rate the holder
 * names the most lamports with `maxRent`.
 */
export async function fundingOf(node, accounts, maxRent) {
  if (!accounts.length) return [];
  const terms = await rentTerms(node);
  const funding = [];
  for (const {for: what, size} of accounts) {
    const lamports = encodedRent(terms, size);
    const said = await node.rent(size);
    if (lamports !== said) {
      throw new Error(`the rent of the node does not add up: ${lamports} lamports would be funded for ${what} (${size} bytes), it names ${said}`);
    }
    funding.push({for: what, lamports});
  }
  const total = funding.reduce((sum, {lamports}) => sum + lamports, 0n);
  if (terms.perByte > USUAL_RENT_RATE && (maxRent === undefined || total > maxRent)) {
    throw new Error(`the node's rent is ${terms.perByte} lamports a byte, above ${USUAL_RENT_RATE}: this has the wallet fund ${total} `
      + `lamports of rent; accept it with --max-rent ${total}`);
  }
  return funding;
}
