// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The rent that an instruction signs comes from the node. It is taken only up to what the cluster charges, so that a
// node cannot have a wallet fund more.

/** Lamports of rent exemption per byte, and the bytes an account costs beyond its data. */
export const LAMPORTS_PER_BYTE = 6_960n;
const HEADER = 128n;

export const mostRent = size => (HEADER + BigInt(size)) * LAMPORTS_PER_BYTE;

export async function rentOf(node, size) {
  const lamports = await node.rent(size);
  if (lamports > mostRent(size)) throw new Error(`the node asks ${lamports} lamports of rent for ${size} bytes, more than ${mostRent(size)}`);
  return lamports;
}
