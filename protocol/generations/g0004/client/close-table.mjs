// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The address lookup table of one price source, the last way to fit a close into a packet. Anyone creates one. Nothing
// in it is trusted: `compileV0` takes an entry only where it is exactly an address of the instructions that the client
// built from its own derivation, and every other address stands in the message itself.
import {decodeLookupTable, findProgramAddress} from '../../../../client/lib/solana.mjs';
import {SYSTEM_PROGRAM} from './addresses.mjs';
import {pack} from './bytes.mjs';
import {payer, readonly, signer, writable} from './instructions/metas.mjs';

export const ALT_PROGRAM = 'AddressLookupTab1e1111111111111111111111111';
/** The lookup program's instructions that are used here. */
const OP = {create: 0, extend: 2};

/** The account's type word and the slot of a table that nobody has deactivated. */
const TABLE = 1;
const ACTIVE = (1n << 64n) - 1n;
/** The most addresses that one `ExtendLookupTable` takes here, so that it fits one packet. */
const PER_EXTEND = 20;

/** The bytes of a table's account with `count` addresses, whose rent its maker pays. */
export const tableSize = count => 56 + 32 * count;

/** The table at `address`, as `compileV0` takes it, or null: one of the lookup program that is not being closed. */
export async function tableAt(node, address) {
  const [account] = await node.load([address]);
  const data = account?.owner === ALT_PROGRAM ? account.data : null;
  if (!data || data.length < 56 || data.readUInt32LE(0) !== TABLE || data.readBigUInt64LE(4) !== ACTIVE) return null;
  return {key: address, addresses: decodeLookupTable(data)};
}

export async function readTable(node, address) {
  const table = await tableAt(node, address);
  if (!table) throw new Error(`there is no lookup table in use at ${address}`);
  return table;
}

/** What a table can carry of these instructions: every account that neither signs nor is a program, less `holder`'s. */
export function tableAddresses(instructions, holder = []) {
  const left = new Set([...holder, ...instructions.map(ix => ix.programId),
    ...instructions.flatMap(ix => ix.keys.filter(meta => meta.isSigner).map(meta => meta.pubkey))]);
  return [...new Set(instructions.flatMap(ix => ix.keys.map(meta => meta.pubkey)))].filter(address => !left.has(address));
}

/** The instructions that make a table of `addresses`, `wallet` paying and holding its authority. */
export function createTable(wallet, recentSlot, addresses) {
  const {address: table, bump} = findProgramAddress([pack(['key', wallet]), pack(['u64', recentSlot])], ALT_PROGRAM);
  const call = (keys, ...fields) => ({programId: ALT_PROGRAM, keys: [...keys, readonly(SYSTEM_PROGRAM)], data: pack(...fields)});
  const extend = part => call([writable(table), signer(wallet), payer(wallet)], ['u32', OP.extend], ['u64', BigInt(part.length)],
    ...part.map(address => ['key', address]));
  const create = call([writable(table), signer(wallet), payer(wallet)], ['u32', OP.create], ['u64', recentSlot], ['u8', bump]);
  return {table, instructions: [create, ...Array.from({length: Math.ceil(addresses.length / PER_EXTEND)},
    (_, i) => extend(addresses.slice(i * PER_EXTEND, (i + 1) * PER_EXTEND)))]};
}
