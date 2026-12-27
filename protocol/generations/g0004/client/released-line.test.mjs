// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// A coin of the released generation whose market has not started: the wallet's money on the released DEX is told and
// leaves, although the coin has no pool that would name the line.
import assert from 'node:assert/strict';
import {test} from 'node:test';
import {LAYOUTS, PORTFOLIO_SIZE} from '../../g0003/client/core-accounts.mjs';
import {decodeBase58} from '../../../../client/lib/solana.mjs';
import {nodeOf} from './exit-cli.mjs';
import {PORTFOLIO, SITE, address, coin, connection} from './exit-fixtures.mjs';
import {transaction} from './exits.mjs';
import {holdings} from './holdings.mjs';
import {MAGIC} from './core-accounts.mjs';
import {RELEASED_DEX_SIZE} from './deployments.mjs';

const WALLET = address(40);
const RELEASED_SITE = {...SITE, layout: 'g0003'};

/** The coin of the fixtures with the DEX and a portfolio of the released line, behind a node that lists by filter. */
function releasedNode() {
  const accounts = coin(WALLET);
  const dex = Buffer.alloc(RELEASED_DEX_SIZE);
  dex.writeUInt32LE(MAGIC.dex, 0);
  decodeBase58(SITE.quoteMint, 32).copy(dex, 8);
  decodeBase58(SITE.vault, 32).copy(dex, 40);
  accounts.set(SITE.dex, {owner: SITE.core, data: dex});
  const data = Buffer.alloc(PORTFOLIO_SIZE);
  data.writeUInt32LE(MAGIC.portfolio, 0);
  decodeBase58(SITE.dex, 32).copy(data, LAYOUTS.portfolio.dex[1]);
  decodeBase58(WALLET, 32).copy(data, LAYOUTS.portfolio.owner[1]);
  data.writeBigUInt64LE(7n, LAYOUTS.portfolio.capital[1]);
  accounts.set(PORTFOLIO, {owner: SITE.core, data});
  const lists = async (program, [{dataSize}, {memcmp}]) => [...accounts].filter(([, held]) => held.owner === program
    && held.data.length === dataSize
    && held.data.subarray(memcmp.offset, memcmp.offset + 32).equals(decodeBase58(memcmp.bytes, 32)))
    .map(([pubkey, account]) => ({pubkey, account}));
  return nodeOf({...connection(accounts), getProgramAccounts: lists});
}

test('free money on the released DEX is told while the coin has no market', async () => {
  const rows = await holdings(RELEASED_SITE, releasedNode(), WALLET);
  assert.deepEqual(rows.map(({holding, amount, send, portfolio}) => ({holding, amount, send, portfolio})),
    [{holding: 'free trading money', amount: 7n, send: 'withdraw', portfolio: PORTFOLIO}]);
});

test('and is withdrawn with the released instruction', async () => {
  const {instructions, summary} = await transaction(RELEASED_SITE, releasedNode(), WALLET, 'withdraw', {portfolio: PORTFOLIO});
  assert.equal(instructions.at(-1).programId, SITE.core);
  assert.deepEqual(summary.filter(step => step.does === 'withdraws').map(step => [step.usdcBaseUnits, step.from]), [[7n, PORTFOLIO]]);
});
