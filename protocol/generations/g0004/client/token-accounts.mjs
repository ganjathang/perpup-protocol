// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Token accounts and mints of SPL Token.
import {TOKEN_PROGRAM} from './addresses.mjs';
import {fields} from './records.mjs';

export const SIZE = {tokenAccount: 165, mint: 82};

const TOKEN_ACCOUNT = {mint: ['key', 0], owner: ['key', 32], amount: ['u64', 64], delegateTag: ['u32', 72], delegate: ['key', 76],
  state: ['u8', 108], nativeTag: ['u32', 109], nativeReserve: ['u64', 113], delegatedAmount: ['u64', 121],
  closeAuthorityTag: ['u32', 129], closeAuthority: ['key', 133]};
const MINT = {supply: ['u64', 36], decimals: ['u8', 44], initialized: ['u8', 45], freezeTag: ['u32', 46]};

export const LAYOUTS = {tokenAccount: TOKEN_ACCOUNT, mint: MINT};

const read = (layout, size) => account =>
  (account?.owner === TOKEN_PROGRAM && account.data.length === size ? fields(layout, account.data) : null);

export const readTokenAccount = read(TOKEN_ACCOUNT, SIZE.tokenAccount);
export const readMint = read(MINT, SIZE.mint);
