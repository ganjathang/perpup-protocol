// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What is read from a node has to be whole. An answer that is short, lacks an account that another answer named or
// disagrees with it is an error, never a holding that is left out.
import {decodeBase58} from '../../../../client/lib/solana.mjs';

export class Incomplete extends Error {
  constructor(what) {
    super(`${what}. This says nothing about what the wallet holds: run the command again, or name another node with --rpc.`);
  }
}

/** `account`, which another answer says is there. */
export function present(account, what) {
  if (!account) throw new Incomplete(`the node did not give ${what}, which another of its answers names`);
  return account;
}

/** What `read` makes of an account that a listing of the program's accounts gave. */
export function readable(read, what) {
  if (!read) throw new Incomplete(`the node listed ${what} that cannot be read`);
  return read;
}

/** The accounts of a listing, each checked against what was asked for. */
export function checkListed(found, program, size, offset, key) {
  const wanted = decodeBase58(key, 32);
  if (!Array.isArray(found) || !found.every(({owner, data}) => owner === program && data?.length === size
    && data.subarray(offset, offset + 32).equals(wanted))) {
    throw new Incomplete('the node listed accounts that are not what was asked for');
  }
  return found;
}

/**
 * `read`, and once more where the node's answers did not fit together: an account that was closed between two of them is
 * gone from both then. What stays incomplete is thrown.
 */
export async function again(node, read) {
  try {
    return await read();
  } catch (error) {
    if (!(error instanceof Incomplete)) throw error;
    const found = await read();
    node.note?.('the answers of the node did not fit together the first time, so everything was read again');
    return found;
  }
}

/** The accounts of a listing as they are now: what is decided on an account is decided on its newest read. */
export async function newest(node, listed) {
  if (!listed.length) return [];
  const now = await node.load(listed.map(({address}) => address));
  return listed.map(({address}, i) => ({address, ...present(now[i], `the account ${address}`)}));
}
