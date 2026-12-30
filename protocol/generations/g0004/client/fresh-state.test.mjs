// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What a command decides on is read at its newest, and only what its instruction needs can stop it.
import assert from 'node:assert/strict';
import {test} from 'node:test';
import {LAYOUTS as RELEASED_LAYOUTS, PORTFOLIO_SIZE} from '../../g0003/client/core-accounts.mjs';
import * as releasedLp from '../../g0003/client/instructions/lp.mjs';
import {decodeBase58} from '../../../../client/lib/solana.mjs';
import {MAGIC, SIZE} from './core-accounts.mjs';
import {PORTFOLIO, SITE, address, portfolio} from './exit-fixtures.mjs';
import * as lp from './instructions/lp.mjs';
import {RELEASED} from './lines.mjs';
import {TOKEN_PROGRAM, requestAddress} from './addresses.mjs';
import {POOL_COMMANDS} from './pool-commands.mjs';
import {poolView} from './pool-snapshot.mjs';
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

/** A node that lists nothing and has the request, in `state`, at the address its number gives. */
const unlisted = state => ({list: async () => [], load: async keys => keys.map(key =>
  (key === requestAddress(SITE.wrapper, POOL, WALLET, 3) ? request(state) : null))});

const LINES = {
  'this line': (node, command, args) => {
    const pool = {...POOL_ACCOUNTS, price: address(69), record: {}, found: {state: 'gone'}};
    return POOL_COMMANDS[command](SITE, node, WALLET, args, pool, poolView(SITE, node, WALLET, pool));
  },
  'the released line': (node, command, args) => releasedInstructions(SITE, node, WALLET, command, args,
    {record: {}, key: POOL, context: POOL_ACCOUNTS}),
};

test('a request named by its number is read at its address, also where the node lists nothing', async () => {
  const at = requestAddress(SITE.wrapper, POOL, WALLET, 3);
  for (const [name, run] of Object.entries(LINES)) {
    for (const [command, state] of [['execute', 0], ['cancel', 0], ['collect', 3]]) {
      const [instruction] = await run(unlisted(state), command, {...ARGS, nonce: 3});
      assert.ok(instruction.keys.some(({pubkey}) => pubkey === at), `${name}: ${command}`);
      await assert.rejects(run(unlisted(state), command, {...ARGS, nonce: 4}), /there is no such request/, `${name}: ${command} of another number`);
    }
    await assert.rejects(run(unlisted(3), 'execute', {...ARGS, nonce: 3}), /there is no such request/, `${name}: not pending`);
  }
});

test('a request returned for another pool or requester is refused', async () => {
  const at = requestAddress(SITE.wrapper, POOL, WALLET, 3);
  for (const [name, run] of Object.entries(LINES)) {
    for (const [command, state] of [['execute', 0], ['cancel', 0], ['collect', 3]]) {
      for (const [field, offset] of [['pool', 16], ['requester', 48]]) {
        const account = request(state);
        put(account.data, offset, OTHER);
        const node = {list: async () => [], load: async keys => keys.map(key => (key === at ? account : null))};
        await assert.rejects(run(node, command, {...ARGS, nonce: 3}), /of another pool or wallet/, `${name}: ${command}, another ${field}`);
      }
    }
  }
});

test('anyone can still execute the request of another wallet', () => {
  const record = {pool: POOL, user: WALLET, quoteAccount: ARGS.userQuote, shareAccount: ARGS.userShares, kind: 0, flags: 0, lot: 0, nonce: 3};
  for (const instruction of [
    lp.executeRequest({...POOL_ACCOUNTS, price: address(69), record: {}}, {payer: OTHER, request: REQUEST, record}),
    releasedLp.executeLpRequest(POOL_ACCOUNTS, {payer: OTHER, request: REQUEST, record, lot: null}),
  ]) {
    assert.deepEqual(instruction.keys.filter(({isSigner}) => isSigner).map(({pubkey}) => pubkey), [OTHER]);
    assert.ok(instruction.keys.some(({pubkey}) => pubkey === REQUEST));
  }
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

test('the payment of a released redemption is what one simulation pays into an account that it opens itself', async () => {
  const token = amount => {
    const data = Buffer.alloc(165);
    data.writeBigUInt64LE(amount, 64);
    data[108] = 1;
    return {owner: TOKEN_PROGRAM, data};
  };
  // The account holds 1,000 in every read and 1,200 where the simulation starts, which pays 300.
  const usual = address(67);
  const redeem = codeOf => {
    const node = {rent: async () => 2_039_280n, load: async keys => keys.map(() => token(1_000n)), simulate: async (instructions, _, addresses) => {
      const opened = new Set(instructions.slice(0, -1).flatMap(ix => ix.keys.filter(key => key.isWritable).map(key => key.pubkey)));
      const code = codeOf(opened.size > 0);
      const paid = instructions.at(-1).keys.at(-1).pubkey;
      return {code, accounts: addresses.map(key => token((opened.has(key) ? 0n : 1_200n) + (key === paid ? 300n : 0n)).data)};
    }};
    return endInstructions(SITE, node, WALLET, 'redeem', {shares: 5n, userQuote: usual, userShares: address(68)},
      {...POOL_ACCOUNTS, quoteMint: address(66), tokenProgram: TOKEN_PROGRAM, record: {}});
  };
  await assert.rejects(redeem(() => null), /now 5 shares pay 300$/);
  await assert.rejects(redeem(() => 1442), /redeem is refused now \(1442\)$/);
  // The redemption itself passes, only the account to measure it on cannot be opened: no payment is told.
  await assert.rejects(redeem(opens => (opens ? 1 : null)), /the payment cannot be told.*2039280 lamports/);
});
