// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The deployments that this client knows, from the records of this repository, and the layout of each one's DEX.
// Nothing is listed or built for programs that are not here: two releases can share the head of an account and differ
// behind it.
import {readFileSync} from 'node:fs';
import {TOKEN_PROGRAM} from './addresses.mjs';
import {MAGIC, SIZE} from './core-accounts.mjs';

/** The released line's DEX account starts with the same bytes as this line's and is longer. */
export const RELEASED_DEX_SIZE = 136;
const DEX_SIZE = {released: RELEASED_DEX_SIZE, current: SIZE.dex};

function recorded(file, line) {
  const release = JSON.parse(readFileSync(new URL(`../../../devnet/releases/${file}`, import.meta.url), 'utf8'));
  const {register, curve, wrapper, core, adapter, matcher} = release.programs;
  return {line, name: release.generation, fields: {register, curve, wrapper, core, adapterProgram: adapter, matcherProgram: matcher,
    dex: release.dex, vault: release.dexVault, quoteMint: release.quoteMint, tokenProgram: TOKEN_PROGRAM}};
}
const RECORDED = [recorded('2026-12-24-g0003-devnet.json', 'released')];
const local = new Set();

/** For the tests and the simulator: a Core that they loaded themselves, its line told by the layout of its DEX. */
export const acceptLocal = core => local.add(core);

/** The deployment that a configuration names, or an error. */
export function deploymentOf(site) {
  const found = RECORDED.find(({fields}) => fields.core === site.core);
  if (found) {
    const other = Object.keys(found.fields).find(name => found.fields[name] !== site[name]);
    if (other) throw new Error(`the configuration does not match the recorded release ${found.name}: ${other} should be ${found.fields[other]}`);
    return found;
  }
  if (local.has(site.core)) return {line: null};
  throw new Error(`this client does not know the programs of this configuration, so nothing was listed or built: it works with `
    + `${RECORDED.map(release => release.name).join(', ')} as recorded in protocol/devnet/releases`);
}

/** `released` or `current`, by the DEX account of the deployment. */
export function lineOfDex({line}, {data}) {
  const found = data.length >= 4 && data.readUInt32LE(0) === MAGIC.dex && Object.keys(DEX_SIZE).find(name => DEX_SIZE[name] === data.length);
  if (!found || (line && line !== found)) {
    throw new Error('this client does not know the layout of the DEX at the dex address, so nothing was listed or built');
  }
  return found;
}
