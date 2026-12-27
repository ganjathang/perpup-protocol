// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What a command decides on is read at its newest, and only what its instruction needs can stop it.
import assert from 'node:assert/strict';
import {test} from 'node:test';
import {LAYOUTS as RELEASED_LAYOUTS, PORTFOLIO_SIZE} from '../../g0003/client/core-accounts.mjs';
import {decodeBase58} from '../../../../client/lib/solana.mjs';
import {MAGIC, SIZE} from './core-accounts.mjs';
import {PORTFOLIO, SITE, address, portfolio} from './exit-fixtures.mjs';
import {RELEASED} from './lines.mjs';
import {POOL_COMMANDS} from './pool-commands.mjs';
import {PORTFOLIO_COMMANDS} from './portfolio-commands.mjs';
import {endInstructions} from './released-end.mjs';
import {releasedInstructions} from './released.mjs';

const [WALLET, POOL, REQUEST, MARKET, OTHER] = [40, 60, 61, 62, 63].map(address);
const put = (data, offset, key) => decodeBase58(key, 32).copy(data, offset);
const POOL_ACCOUNTS = {wrapper: SITE.wrapper, pool: POOL, depositEscrow: address(64), shareEscrow: address(65), shareMint: address(66),
  quoteMint: SITE.quoteMint, tokenProgram: SITE.tokenProgram};

function request(state) {
  const data = Buffer.alloc(208);
  data.write('PULPRQ02', 'latin1');
  data[11] = state;
  data.writeUInt32LE(3, 12);
  put(data, 16, POOL);
  put(data, 48, WALLET);
  return {address: REQUEST, owner: SITE.wrapper, data};
}

/** The listing still shows the request as pending; the account itself owes its payment by now. */
const movedOn = {list: async () => [request(0)], load: async () => [request(3)]};
const ARGS = {named: {}, userQuote: address(67), userShares: address(68)};

test('collect takes the request as it is now, not as the listing showed it', async () => {
  const [instruction] = await POOL_COMMANDS.collect(SITE, movedOn, WALLET, ARGS, POOL_ACCOUNTS);
  assert.equal(instruction.keys[2].pubkey, REQUEST);
  const [released] = await releasedInstructions(SITE, movedOn, WALLET, 'collect', ARGS, {record: {}, key: POOL, context: POOL_ACCOUNTS});
  assert.equal(released.keys[2].pubkey, REQUEST);
});

/** A node that has this portfolio and no market at all. */
const only = account => ({load: async keys => keys.map(key => (key === PORTFOLIO ? account : null))});

test('a claim of the released line reads no market of another position', async () => {
  const data = Buffer.alloc(PORTFOLIO_SIZE);
  const {portfolio: header, leg, legsAt} = RELEASED_LAYOUTS;
  data.writeUInt32LE(MAGIC.portfolio, 0);
  put(data, header.dex[1], SITE.dex);
  put(data, header.owner[1], WALLET);
  data[legsAt] = 1;
  put(data, legsAt + leg.market[1], OTHER);
  const [claim] = await endInstructions({...SITE, line: RELEASED}, only({owner: SITE.core, data}), WALLET, 'claim', {portfolio: PORTFOLIO},
    {core: SITE.core, dex: SITE.dex, market: MARKET});
  assert.deepEqual(claim.keys.map(({pubkey}) => pubkey), [SITE.dex, MARKET, PORTFOLIO]);
});

test('a claim of this line reads no market at all', async () => {
  const account = portfolio(WALLET);
  for (const [place, market] of [OTHER, MARKET].entries()) {
    const at = SIZE.portfolioHeader + place * SIZE.leg;
    account.data[at] = 1;
    put(account.data, at + 16, market);
  }
  const [claim] = await PORTFOLIO_COMMANDS.claim(SITE, only(account), WALLET, {portfolio: PORTFOLIO}, {pool: {market: MARKET}});
  assert.equal(claim.data.at(-1), 1);
});
