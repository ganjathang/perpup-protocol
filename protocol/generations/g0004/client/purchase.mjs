// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Data of a purchase, opcode 2. Opcode 1 is retired, so this module cannot write an earlier layout.
import {pack} from './bytes.mjs';

export const PURCHASE_OPCODE = 2;
const FIELDS = [['net', 'u64'], ['maxSpend', 'u64'], ['minShares', 'u64'], ['epoch', 'u16'], ['resetNonce', 'u16'], ['release', 'u64']];

/** Exactly the six named fields; a missing or a further one is refused. */
export function purchaseData(purchase) {
  const unknown = Object.keys(purchase).filter(name => !FIELDS.some(([field]) => field === name));
  const missing = FIELDS.filter(([field]) => purchase[field] === undefined).map(([field]) => field);
  if (unknown.length || missing.length) throw new TypeError(`purchase: missing [${missing}], unknown [${unknown}]`);
  return pack(['u8', PURCHASE_OPCODE], ...FIELDS.map(([field, type]) => [type, purchase[field]]));
}
