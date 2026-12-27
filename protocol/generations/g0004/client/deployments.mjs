// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Which layout a deployment's DEX has. A Core of a release record of this repository has a known one; for any other the
// configuration names it, because two releases can share the head of an account and differ behind it.
import {readFileSync} from 'node:fs';
import {MAGIC, SIZE} from './core-accounts.mjs';

/** The released line's DEX account starts with the same bytes as this line's and is longer. */
export const RELEASED_DEX_SIZE = 136;
const DEX_SIZE = {released: RELEASED_DEX_SIZE, current: SIZE.dex};
/** The values of `layout` in a configuration, and their lines. */
export const LAYOUT_LINES = {g0003: 'released', g0004: 'current'};

const RECORDED = JSON.parse(readFileSync(new URL('../../../devnet/releases/2026-12-24-g0003-devnet.json', import.meta.url), 'utf8')).programs.core;

/** The line of the deployment that a configuration names. */
export function deploymentOf({core, layout}) {
  if (core === RECORDED) return 'released';
  if (Object.hasOwn(LAYOUT_LINES, layout ?? '')) return LAYOUT_LINES[layout];
  throw new Error('this client does not know the Core of this configuration, so it cannot tell how its accounts are laid out: add '
    + `"layout": "${Object.keys(LAYOUT_LINES).join('" or "')}" to the configuration`);
}

/** The line, if the DEX account has its layout. */
export function lineOfDex(line, {data}) {
  if (data.length !== DEX_SIZE[line] || data.readUInt32LE(0) !== MAGIC.dex) {
    throw new Error('this client cannot read the DEX at the dex address: it does not have the layout of this deployment');
  }
  return line;
}
