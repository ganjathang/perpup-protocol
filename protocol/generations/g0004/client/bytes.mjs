// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Little-endian fields of instructions and accounts. 64-bit values are BigInt everywhere.
import {decodeBase58, encodeBase58} from '../../../../client/lib/solana.mjs';

export const ZERO_KEY = '11111111111111111111111111111111';

/** Whether this is an address in its one text form. */
export function isKey(value) {
  if (typeof value !== 'string') return false;
  try { return encodeBase58(decodeBase58(value, 32)) === value; } catch { return false; }
}

const INTEGERS = {u8: [1, false], i8: [1, true], u16: [2, false], u32: [4, false], i32: [4, true], u64: [8, false], i64: [8, true]};

/** Bytes a field of this type takes. `bytes:24` and `zero:7` carry their own length. */
export function sizeOf(type) {
  if (INTEGERS[type]) return INTEGERS[type][0];
  if (type === 'key') return 32;
  const size = Number(/^(?:bytes|zero):(\d+)$/.exec(type)?.[1]);
  if (!size) throw new Error(`unknown field type ${type}`);
  return size;
}

function packInteger(type, value) {
  const [size, signed] = INTEGERS[type];
  if (typeof value !== 'bigint' && !Number.isSafeInteger(value)) throw new RangeError(`${type}: ${value} is not an exact integer`);
  const bits = BigInt(size * 8);
  const wide = BigInt(value);
  const fits = signed ? BigInt.asIntN(Number(bits), wide) === wide : BigInt.asUintN(Number(bits), wide) === wide;
  if (!fits) throw new RangeError(`${type}: ${value} is out of range`);
  const out = Buffer.alloc(8);
  out.writeBigUInt64LE(BigInt.asUintN(64, wide));
  return out.subarray(0, size);
}

/** Joins `[type, value]` pairs: integers, `key` (base58) and `bytes:<length>`. */
export function pack(...fields) {
  return Buffer.concat(fields.map(([type, value]) => {
    if (INTEGERS[type]) return packInteger(type, value);
    const size = sizeOf(type);
    const bytes = type === 'key' ? decodeBase58(value, 32) : Buffer.from(value);
    if (bytes.length !== size) throw new RangeError(`${type}: got ${bytes.length} bytes`);
    return bytes;
  }));
}

/** One field; 64-bit integers as BigInt, smaller ones as numbers, keys as base58. */
export function unpack(type, data, at) {
  const end = at + sizeOf(type);
  if (at < 0 || end > data.length) throw new RangeError(`${type} at ${at} ends behind the data of ${data.length} bytes`);
  const bytes = data.subarray(at, end);
  if (type === 'key') return encodeBase58(bytes);
  if (!INTEGERS[type]) return Buffer.from(bytes);
  const [size, signed] = INTEGERS[type];
  const wide = bytes.toReversed().reduce((value, byte) => (value << 8n) | BigInt(byte), 0n);
  const value = signed ? BigInt.asIntN(size * 8, wide) : wide;
  return size === 8 ? value : Number(value);
}

