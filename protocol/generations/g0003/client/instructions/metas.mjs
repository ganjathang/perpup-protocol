// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Account metas in the notation of the contract: S signs, W is written.
export const readonly = pubkey => ({pubkey, isSigner: false, isWritable: false});
export const writable = pubkey => ({pubkey, isSigner: false, isWritable: true});
export const signer = pubkey => ({pubkey, isSigner: true, isWritable: false});
export const payer = pubkey => ({pubkey, isSigner: true, isWritable: true});
