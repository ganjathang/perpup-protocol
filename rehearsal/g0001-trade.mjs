// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import {Keypair} from '../client/lib/solana.mjs';
import {associatedTokenAddress, build} from '../client/lib/perpup.mjs';
import {ix, PFL} from '../protocol/generations/curve-first-1/release/rehearse-market.mjs';

export function tradeFixture({terms, dexVault, feed, market, portfolio, matcher, adapter, oracle,
  payer, webHolder, send, read, publish, conn}) {
  const p = {...terms.programs, dex:terms.dex, quoteMint:terms.quoteMint, dexVault};
  const m = {portfolio, market, ctx:matcher, adapter, oracle};
  return async function tradeRoundTrip(submit) {
    const owner = submit ? webHolder : payer.publicKey;
    assert.ok(owner);
    const quote = associatedTokenAddress(owner, p.quoteMint);
    const margin = 20_000_000n;
    const quantity = 49_900n;
    const account = Keypair.generate();
    const trader = account.publicKey;
    await send(build.createAccount(payer.publicKey, trader, await conn.getMinimumBalanceForRentExemption(PFL.size),
      PFL.size, p.core), [account]);
    if (!submit) await send([build.createAta(owner, owner, p.quoteMint), build.mintTo(p.quoteMint, quote, owner, margin)]);
    async function run(step, instructions) {
      if (!submit) return send(instructions);
      return submit({step, trader, market, portfolio, matcher, feed, quantity:String(quantity),
        instructions: instructions.map(i => ({...i, data:[...i.data]}))});
    }
    await run('setup', [ix.initPortfolio(p, trader, owner), ix.depositCollateral(p, trader, owner, quote, margin)]);
    assert.equal((await read(trader)).readBigUInt64LE(88), margin);
    const assertion = long => {
      const data = Buffer.alloc(10);
      data[0] = 17;
      if (long) { data[1] = 1; data.writeBigUInt64LE(quantity, 2); }
      return {programId:p.launch, data, keys:[trader, market].map(pubkey => ({pubkey, isSigner:false, isWritable:false}))};
    };
    for (const opening of [true, false]) {
      await publish({aggregate:true});
      const refresh = opening ? [] : [ix.refreshLeg(p, m, portfolio), ix.refreshLeg(p, m, trader)];
      await run(opening ? 'open' : 'close', [ix.adapterCrank(p, m, feed), ...refresh, assertion(!opening),
        ix.trade(p, m, trader, owner, feed, {mode:opening ? 0 : 1, long:true, maxQty:quantity,
          limitPrice:opening ? 20_000_000n : 1n}), assertion(opening)]);
      const state = await read(trader);
      assert.equal(state.readBigUInt64LE(192), opening ? quantity : 0n);
      assert.equal((await read(portfolio)).readBigUInt64LE(192), opening ? quantity : 0n);
    }
    return {trader, quantity:String(quantity), capital:String((await read(trader)).readBigUInt64LE(88))};
  };
}
