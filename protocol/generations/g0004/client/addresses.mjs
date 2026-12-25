// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Addresses that the pinned Core and Adapter search themselves.
import {findProgramAddress} from '../../../../client/lib/solana.mjs';
import {pack} from './bytes.mjs';

export const SYSTEM_PROGRAM = '11111111111111111111111111111111';
export const TOKEN_PROGRAM = 'TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA';
export const INSTRUCTIONS_SYSVAR = 'Sysvar1nstructions1111111111111111111111111';

const derive = (program, tag, key) => findProgramAddress([Buffer.from(tag), pack(['key', key])], program);

export const vaultAddress = (core, dex) => derive(core, 'dvlt', dex).address;
/** The key that a market names as its price key, for the Adapter whose account is `adapter`. */
export const oracleAuthorityAddress = (adapterProgram, adapter) => derive(adapterProgram, 'orac', adapter).address;
