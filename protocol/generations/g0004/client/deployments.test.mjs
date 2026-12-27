// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Nothing is listed or built for programs that the client does not know, nor on a DEX that disagrees with the
// configuration, and no command takes a portfolio of another DEX.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {test} from 'node:test';
import {LAYOUTS, PORTFOLIO_SIZE} from '../../g0003/client/core-accounts.mjs';
import {decodeBase58} from '../../../../client/lib/solana.mjs';
import {MAGIC} from './core-accounts.mjs';
import {nodeOf} from './exit-cli.mjs';
import {PORTFOLIO, SITE, address, coin, connection, portfolio} from './exit-fixtures.mjs';
import {exitInstructions} from './exits.mjs';
import {holdings} from './holdings.mjs';
import {RELEASED} from './lines.mjs';
import {PORTFOLIO_COMMANDS} from './portfolio-commands.mjs';
import {endInstructions} from './released-end.mjs';

const WALLET = address(40);
const manifest = name => JSON.parse(readFileSync(new URL(`../../../devnet/releases/${name}`, import.meta.url), 'utf8'));

function dexOf(size, {core = SITE.core, quoteMint = SITE.quoteMint, vault = SITE.vault} = {}) {
  const data = Buffer.alloc(size);
  data.writeUInt32LE(MAGIC.dex, 0);
  decodeBase58(quoteMint, 32).copy(data, 8);
  decodeBase58(vault, 32).copy(data, 40);
  return {owner: core, data};
}

/** A node over `accounts` that counts its listings. */
function counting(accounts) {
  const fake = connection(accounts);
  fake.listings = 0;
  fake.getProgramAccounts = async () => { fake.listings += 1; return []; };
  return fake;
}

async function refused(site, accounts, why) {
  const fake = counting(accounts);
  await assert.rejects(holdings(site, nodeOf(fake), WALLET), why);
  await assert.rejects(exitInstructions(site, nodeOf(fake), WALLET, 'withdraw', {portfolio: PORTFOLIO}), why);
  assert.equal(fake.listings, 0);
}

test('programs of no known release are refused before anything is listed', async () => {
  const site = {...SITE, core: address(90)};
  await refused(site, new Map([...coin(WALLET), [SITE.dex, dexOf(136, {core: site.core})]]), /does not know the programs/);
});

test('an earlier release with the same head of a DEX is not read as the released line', async () => {
  const {identities, quoteMint} = manifest('2026-12-19-g0001-devnet.json');
  const site = {...SITE, core: identities.CORE_PROGRAM, dex: identities.DEX, quoteMint};
  await refused(site, new Map([...coin(WALLET), [site.dex, dexOf(136, {core: site.core, quoteMint})]]), /does not know the programs/);
});

test('a configuration that differs from the record of its release is refused', async () => {
  const {programs} = manifest('2026-12-24-g0003-devnet.json');
  await refused({...SITE, core: programs.core}, coin(WALLET), /does not match the recorded release g0003/);
});

test('the DEX must name the quote mint and the vault of the configuration, and a layout that is known', async () => {
  const withDex = dex => new Map([...coin(WALLET), [SITE.dex, dex]]);
  for (const size of [80, 136]) {
    await refused(SITE, withDex(dexOf(size, {quoteMint: address(91)})), /disagrees with the chain: quoteMint/);
    await refused(SITE, withDex(dexOf(size, {vault: address(92)})), /disagrees with the chain: vault/);
  }
  await refused(SITE, withDex(dexOf(104)), /does not know the layout of the DEX/);
});

function releasedPortfolio(dex) {
  const data = Buffer.alloc(PORTFOLIO_SIZE);
  data.writeUInt32LE(MAGIC.portfolio, 0);
  decodeBase58(dex, 32).copy(data, LAYOUTS.portfolio.dex[1]);
  decodeBase58(WALLET, 32).copy(data, LAYOUTS.portfolio.owner[1]);
  return {owner: SITE.core, data};
}

for (const [line, account] of [['this line', () => { const found = portfolio(WALLET); decodeBase58(address(93), 32).copy(found.data, 8); return found; }],
  ['the released line', () => releasedPortfolio(address(93))]]) {
  test(`no command of ${line} takes a portfolio of another DEX`, async () => {
    const site = line === 'this line' ? SITE : {...SITE, line: RELEASED};
    const fake = counting(new Map([...coin(WALLET), [PORTFOLIO, account()]]));
    let simulations = 0;
    fake.simulate = async () => { simulations += 1; return {err: null, logs: [], accounts: []}; };
    const node = nodeOf(fake);
    const found = {pool: {market: address(50), portfolio: address(99)}};
    const args = {portfolio: PORTFOLIO, limit: 1n};
    for (const command of ['withdraw', 'refresh', 'close', 'clear', 'liquidate', 'claim']) {
      if (command === 'liquidate' && site.line) continue;
      await assert.rejects(PORTFOLIO_COMMANDS[command](site, node, WALLET, args, found), /belongs to another DEX/, command);
    }
    if (site.line) {
      for (const command of ['clear', 'claim']) {
        await assert.rejects(endInstructions(site, node, WALLET, command, args, {core: SITE.core, dex: SITE.dex, market: address(50)}),
          /belongs to another DEX/, command);
      }
    }
    assert.equal(simulations, 0);
  });
}
