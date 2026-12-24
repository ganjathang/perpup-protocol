// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

import assert from 'node:assert/strict';
import {mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import test from 'node:test';
import {decodeBase58, Keypair} from '../../../../client/lib/solana.mjs';
import {readPortfolio} from './core-accounts.mjs';
import {loadSuite} from './fixtures/load.mjs';
import {DEVNET_GENESIS, runKeeper} from './keeper-cli.mjs';
import {explainKeeperClose, planKeeper} from './keeper.mjs';

const {identities, find} = loadSuite('risk');
const beforeBreach = find('Takeover: one refresh before the breach');
const breach = find('Takeover: at the breach');
const insolvent = find('Bankruptcy: an insolvent owner');
const deadPosition = find('Clearing: nothing of it is open');
const windDown = loadSuite('liquidation').find('Clearing: a position in wind-down');
const claim = find('Claim: profit after the resolution');

function input(vector) {
  const {market, owner, taker} = vector.inputs;
  const ix = vector.instructions.at(-1);
  return {context: {...identities, market}, accounts: vector.before, slot: BigInt(vector.slot), poolPortfolio: owner,
    receiver: taker, payer: ix.keys[8]?.pubkey, feeAccount: ix.keys[3]?.pubkey};
}

test('the first maintenance breach changes the plan from wait to the recorded takeover', () => {
  assert.deepEqual(planKeeper(input(beforeBreach)).instructions, []);
  const plan = planKeeper(input(breach));
  assert.equal(plan.action, 'takeover');
  assert.deepEqual(plan.instructions, breach.instructions);
  assert.deepEqual(planKeeper({...input(breach), receiver: breach.inputs.owner}).instructions, []);
});

test('bankruptcy emits only the recorded buffer close, with no RefreshLeg or takeover', () => {
  const plan = planKeeper(input(insolvent));
  assert.equal(plan.action, 'bankruptcy');
  assert.deepEqual(plan.instructions, insolvent.instructions);
});

test('a takeover without a receiver waits only after an eligible clear is passed over', () => {
  const {market} = breach.inputs;
  const {owner} = deadPosition.inputs;
  const account = breach.before.get(market);
  const data = Buffer.from(account.data);
  // Keep the pool's long side unchanged and reduce the short side so the recorded small leg rounds to zero.
  data.writeBigUInt64LE(60_000n, 216);
  const accounts = new Map(breach.before);
  accounts.set(market, {...account, data});
  accounts.set(owner, deadPosition.before.get(owner));
  const candidate = {...input(breach), accounts, receiver: undefined};
  assert.equal(planKeeper({...candidate, receiver: breach.inputs.taker}).action, 'takeover');
  const plan = planKeeper(candidate);
  assert.equal(plan.action, 'clear');
  assert.equal(plan.portfolio, owner);
  assert.deepEqual(plan.instructions, deadPosition.instructions);
  const fallback = planKeeper({...candidate, skipPortfolios: new Set([owner])});
  assert.equal(fallback.action, 'wait');
  assert.match(fallback.reason, /takeover requires an empty receiver/);
});

test('a refused Core close explains the loss, payment paths, and withdrawal', () => {
  const explanation = explainKeeperClose(107);
  assert.match(explanation.reason, /could not cover its loss/);
  assert.equal(explanation.steps.length, 4);
  assert.match(explanation.steps[0], /market buffer/);
  assert.match(explanation.steps[1], /clears your position/);
  assert.match(explanation.steps[2], /resolves the market.*claim credits your share/);
  assert.match(explanation.steps[3], /Withdraw/);
  assert.equal(explainKeeperClose(116), null);
});

function worker(t, candidate = input(insolvent)) {
  const directory = mkdtempSync(join(tmpdir(), 'keeper-test-'));
  t.after(() => rmSync(directory, {force: true, recursive: true}));
  const payer = Keypair.generate();
  const options = {config: join(directory, 'config.json'), keypair: join(directory, 'signer.json'), journal: join(directory, 'journal')};
  const {accounts, context, feeAccount = input(insolvent).feeAccount, poolPortfolio, slot} = candidate;
  writeFileSync(options.config, JSON.stringify({...context, poolPortfolio, feeAccount}));
  writeFileSync(options.keypair, JSON.stringify([...payer.secretKey]), {mode: 0o600});
  const asRpc = account => ({owner: account.owner, data: [account.data.toString('base64'), 'base64']});
  const calls = [];
  const rpc = {
    getGenesisHash: async () => { calls.push('genesis'); return DEVNET_GENESIS; },
    call: async (method, params) => {
      calls.push(method);
      const rpcContext = {slot: Number(slot)};
      if (method === 'getProgramAccounts') return {context: rpcContext, value: [...accounts]
        .filter(([, account]) => readPortfolio(account, context.core))
        .map(([pubkey, account]) => ({pubkey, account: asRpc(account)}))};
      assert.equal(method, 'getAccountInfo');
      assert.equal(params[1].minContextSlot, rpcContext.slot);
      return {context: rpcContext, value: asRpc(accounts.get(context.market))};
    },
    getLatestBlockhash: async () => {
      calls.push('blockhash');
      return {blockhash: Keypair.generate().publicKey, lastValidBlockHeight: 100};
    },
    simulate: async wire => {
      calls.push('simulate');
      assert.equal(wire[0], 1);
      assert.deepEqual(wire.subarray(1, 65), Buffer.alloc(64));
      return {err: null};
    },
    height: 100,
    status: null,
    getSignatureStatuses: async (signatures, {searchTransactionHistory}) => {
      calls.push('status');
      assert.deepEqual(signatures, [rpc.packet.signature]);
      assert.equal(searchTransactionHistory, true);
      return [rpc.status];
    },
    getBlockHeight: async level => {
      assert.equal(level, 'finalized');
      return rpc.height;
    },
    sendRawTransaction: async wire => {
      calls.push('send');
      const pending = JSON.parse(readFileSync(join(options.journal, 'pending.json'), 'utf8'));
      assert.deepEqual(wire, Buffer.from(pending.wire, 'base64'));
      assert.notDeepEqual(wire.subarray(1, 65), Buffer.alloc(64));
      rpc.packet = pending;
      throw new Error('RPC disconnected after receiving the packet');
    },
  };
  return {directory, options, rpc, calls};
}

test('the first RPC verifies Devnet before reading local inputs', async () => {
  const rpc = {getGenesisHash: async () => 'another cluster'};
  await assert.rejects(runKeeper({send: true}, rpc), /requires Solana Devnet/);
});

test('dry run simulates with zero signatures and creates no journal', async t => {
  const {directory, options, rpc, calls} = worker(t);
  const result = await runKeeper(options, rpc);
  assert.equal(result.action, 'bankruptcy');
  assert.equal(result.simulation.code, null);
  assert.deepEqual(calls, ['genesis', 'getProgramAccounts', 'getAccountInfo', 'blockhash', 'simulate']);
  assert.deepEqual(readdirSync(directory).sort(), ['config.json', 'signer.json']);
});

for (const [action, send] of [['clear', true], ['claim', false]]) {
  test(`a ${send ? 'sending' : 'dry'} run passes over the first refused ${action}`, async t => {
    const vector = action === 'clear' ? windDown : claim;
    const candidate = input(vector);
    const first = action === 'clear' ? vector.inputs.owner : windDown.inputs.owner;
    if (action === 'claim') {
      candidate.accounts = new Map(candidate.accounts);
      candidate.accounts.set(first, candidate.accounts.get(vector.inputs.owner));
    }
    const accepted = claim.inputs.owner;
    assert.ok(first < accepted);
    const {options, rpc, calls} = worker(t, candidate);
    const simulate = rpc.simulate;
    let acceptedMessage;
    rpc.simulate = async wire => {
      await simulate(wire);
      const portfolio = calls.filter(call => call === 'simulate').length === 1 ? first : accepted;
      assert.ok(wire.includes(decodeBase58(portfolio, 32)));
      if (portfolio === first) return {err: {InstructionError: [0, {Custom: 107}]}};
      acceptedMessage = wire.subarray(65);
      return {err: null};
    };
    const result = await runKeeper({...options, send}, rpc);
    assert.equal(result.action, action);
    assert.equal(calls.filter(call => call === 'simulate').length, 2);
    assert.equal(result.portfolio, accepted);
    assert.deepEqual(result.refusals, [{portfolio: first, code: 107}]);
    if (send) {
      assert.equal(result.outcome, 'pending');
      assert.deepEqual(Buffer.from(rpc.packet.wire, 'base64').subarray(65), acceptedMessage);
    } else {
      assert.equal(result.simulation.code, null);
      assert.ok(!calls.includes('send'));
    }
  });
}

test('exhausting clear candidates reports each refusal and leaves no signed packet', async t => {
  const {options, rpc, calls} = worker(t, input(windDown));
  const portfolios = [windDown.inputs.owner, claim.inputs.owner];
  const errors = [{Custom: 107}, 'InvalidAccountData'];
  const simulate = rpc.simulate;
  let attempts = 0;
  rpc.simulate = async wire => {
    await simulate(wire);
    assert.ok(wire.includes(decodeBase58(portfolios[attempts], 32)));
    return {err: {InstructionError: [0, errors[attempts++]]}};
  };
  const result = await runKeeper({...options, send: true}, rpc);
  assert.equal(result.action, 'wait');
  assert.equal(result.outcome, 'failed');
  assert.deepEqual(result.refusals, [
    {portfolio: portfolios[0], code: 107},
    {portfolio: portfolios[1], code: '{"InstructionError":[0,"InvalidAccountData"]}'},
  ]);
  assert.equal(attempts, 2);
  assert.ok(!calls.includes('send'));
  assert.deepEqual(readdirSync(options.journal), []);
});

for (const [failure, simulate] of [
  [/RPC disconnected/, async () => { throw new Error('RPC disconnected'); }],
  [/BlockhashNotFound/, async () => ({err: 'BlockhashNotFound'})],
]) {
  test(`simulation failure ${failure.source} stops before trying another portfolio`, async t => {
    const {options, rpc, calls} = worker(t, input(windDown));
    rpc.simulate = wire => {
      calls.push('simulate');
      assert.ok(wire.includes(decodeBase58(windDown.inputs.owner, 32)));
      return simulate();
    };
    await assert.rejects(runKeeper({...options, send: true}, rpc), failure);
    assert.equal(calls.filter(call => call === 'simulate').length, 1);
    assert.ok(!calls.includes('send'));
    assert.deepEqual(readdirSync(options.journal), []);
  });
}

test('journal precedes send, and an ambiguous send resumes the same signed packet through the expiry boundary', async t => {
  const {options, rpc, calls} = worker(t);
  const run = () => runKeeper({...options, send: true}, rpc);
  const first = await run();
  assert.equal(first.outcome, 'pending');
  assert.equal(first.signature, rpc.packet.signature);
  assert.deepEqual(calls, ['genesis', 'getProgramAccounts', 'getAccountInfo', 'blockhash', 'simulate', 'send', 'status']);

  calls.length = 0;
  const same = await run();
  assert.deepEqual(same, first);
  assert.deepEqual(calls, ['genesis', 'status', 'send', 'status']);
  assert.equal(same.signature, rpc.packet.signature);

  calls.length = 0;
  rpc.height = 101;
  const expired = await run();
  assert.deepEqual(expired, {...first, outcome: 'expired'});
  assert.deepEqual(calls, ['genesis', 'status', 'status']);
  assert.deepEqual(readdirSync(options.journal), [`${first.signature}.json`]);

  const next = await run();
  assert.equal(next.outcome, 'expired');
  assert.notEqual(next.signature, first.signature);
});

test('a finalized history result settles an ambiguous send without a replacement', async t => {
  const {options, rpc, calls} = worker(t);
  const run = () => runKeeper({...options, send: true}, rpc);
  const first = await run();
  rpc.status = {confirmationStatus: 'finalized', err: null, slot: 123};
  calls.length = 0;
  assert.deepEqual(await run(), {...first, outcome: 'finalized', error: null, slot: 123});
  assert.deepEqual(calls, ['genesis', 'status']);
  assert.deepEqual(readdirSync(options.journal), [`${first.signature}.json`]);
});

test('expiry waits for the second history lookup and accepts a late finalized failure', async t => {
  const {options, rpc, calls} = worker(t);
  const run = () => runKeeper({...options, send: true}, rpc);
  const first = await run();
  rpc.height = 101;
  const lookup = rpc.getSignatureStatuses;
  let reads = 0;
  rpc.getSignatureStatuses = (...args) => {
    reads += 1;
    if (reads === 2) rpc.status = {confirmationStatus: 'finalized', err: {InstructionError: [0, {Custom: 107}]}, slot: 123};
    return lookup(...args);
  };
  calls.length = 0;
  assert.deepEqual(await run(), {...first, outcome: 'failed', error: rpc.status.err, slot: 123});
  assert.deepEqual(calls, ['genesis', 'status', 'status']);
});
