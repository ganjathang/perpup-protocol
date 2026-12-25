// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Fields of an account by a table `{name: [type, offset]}`.
import {unpack} from './bytes.mjs';

export const fields = (layout, data, base = 0) =>
  Object.fromEntries(Object.entries(layout).map(([name, [type, at]]) => [name, unpack(type, data, base + at)]));

/** Whether the account is one of this program's records: owner, exact size and marker. */
export const isRecord = (account, program, size, magic) =>
  account?.owner === program && account.data.length === size && account.data.readUInt32LE(0) === magic;
