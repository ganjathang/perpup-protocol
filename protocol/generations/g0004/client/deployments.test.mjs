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
import {nodeOf, parseSite} from './exit-cli.mjs';
import {PORTFOLIO, RELEASED_SITE, SITE, address, coin, connection, portfolio} from './exit-fixtures.mjs';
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

const unnamed = ({layout, ...site}) => site;
const ADD_FIELD = /add "layout": "g0003" or "g0004" to the configuration/;

test('a Core of no release record needs the layout named, before anything is listed', async () => {
  const site = unnamed({...SITE, core: address(90)});
  await refused(site, new Map([...coin(WALLET), [SITE.dex, dexOf(136, {core: site.core})]]), ADD_FIELD);
});

test('an earlier release with the same head of a DEX is not taken for the released line', async () => {
  const {identities, quoteMint} = manifest('2026-12-19-g0001-devnet.json');
  const site = unnamed({...SITE, core: identities.CORE_PROGRAM, dex: identities.DEX, quoteMint});
  await refused(site, new Map([...coin(WALLET), [site.dex, dexOf(136, {core: site.core, quoteMint})]]), ADD_FIELD);
});

test('any DEX of the recorded Core is read, whatever else the record names', async () => {
  const {programs} = manifest('2026-12-24-g0003-devnet.json');
  const site = unnamed({...RELEASED_SITE, core: programs.core});
  const accounts = new Map([...coin(WALLET, site), [SITE.dex, dexOf(136, {core: site.core})]]);
  assert.deepEqual(await holdings(site, nodeOf(counting(accounts)), WALLET), []);
});

test('the named layout is the one the DEX has to have', async () => {
  const site = {...RELEASED_SITE, core: address(90)};
  const accounts = new Map([...coin(WALLET, site), ...coin(WALLET), [SITE.dex, dexOf(136, {core: site.core})]]);
  assert.deepEqual(await holdings(site, nodeOf(counting(accounts)), WALLET), []);
  await refused({...SITE, core: site.core}, accounts, /cannot read the DEX/);
  assert.equal(parseSite(JSON.stringify(site)).layout, 'g0003');
  assert.throws(() => parseSite(JSON.stringify({...site, layout: 'g0005'})), /"g0003" or "g0004"/);
});

test('sell and reopen read no DEX and need no layout', async () => {
  const site = unnamed({...SITE, core: address(90)});
  const accounts = coin(WALLET);
  accounts.delete(SITE.dex);
  const node = nodeOf(counting(accounts));
  const [reopen] = await exitInstructions(site, node, WALLET, 'reopen');
  assert.equal(reopen.programId, SITE.curve);
  // The sale gets as far as the coin's share mint, which these accounts do not have.
  await assert.rejects(exitInstructions(site, node, WALLET, 'sell', {minOut: 1n}), /no share mint/);
});

test('the DEX must name the quote mint and the vault of the configuration, and a layout that is known', async () => {
  const withDex = (dex, site = SITE) => new Map([...coin(WALLET, site), [SITE.dex, dex]]);
  for (const [size, site] of [[80, SITE], [136, RELEASED_SITE]]) {
    await refused(site, withDex(dexOf(size, {quoteMint: address(91)}), site), /disagrees with the chain: quoteMint/);
    await refused(site, withDex(dexOf(size, {vault: address(92)}), site), /disagrees with the chain: vault/);
  }
  await refused(SITE, withDex(dexOf(104)), /cannot read the DEX/);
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
