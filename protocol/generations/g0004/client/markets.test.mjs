// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {mkdtempSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {test} from 'node:test';
import {compileLegacy, decodeBase58, findProgramAddress} from '../../../../client/lib/solana.mjs';
import {open} from './instructions/curve.mjs';
import {nodeOf, run} from './exit-cli.mjs';
import {CONFIG as FIXTURE_CONFIG, SITE as FIXTURE_SITE, PORTFOLIO, address, connection, dex, portfolio} from './exit-fixtures.mjs';
import {exitInstructions, transaction} from './exits.mjs';
import {holdings} from './holdings.mjs';
import {marketsOf} from './markets.mjs';
import {describe} from './summary.mjs';

const SOL_TOKEN = 'TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA';
const ASSOCIATED_TOKEN = 'ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL';
const SITE = {...FIXTURE_SITE, tokenProgram: SOL_TOKEN};
const CONFIG = {...FIXTURE_CONFIG, tokenProgram: SOL_TOKEN};
const WALLET = address(40);
const FEED = address(42);
const RELEASE = address(43);
const {epoch: _, terms: __, ...COIN} = SITE;
const OFFERS = [SITE.terms, {target: 250_000_000n, curveFee: 170n, tradingFee: 350n}];
const putKey = (data, offset, key) => decodeBase58(key, 32).copy(data, offset);
const keyBytes = key => decodeBase58(key, 32);
const le = (value, size) => {
  const data = Buffer.alloc(8);
  data.writeBigUInt64LE(BigInt(value));
  return data.subarray(0, size);
};
const pda = (program, tag, ...seeds) => findProgramAddress([Buffer.from(tag), ...seeds], program).address;
const ata = mint => findProgramAddress([WALLET, SOL_TOKEN, mint].map(keyBytes), ASSOCIATED_TOKEN).address;
const config = pda(SITE.register, 'rcfg');
const mintRef = pda(FEED, 'mfix', keyBytes(SITE.mint));

function offerAddresses(terms, epoch, number) {
  const offer = createHash('sha256').update('PUOFFER1').update(keyBytes(SITE.mint))
    .update(le(terms.target, 8)).update(le(terms.curveFee, 2)).update(le(terms.tradingFee, 2)).digest();
  const curve = pda(SITE.curve, 'curv', offer, le(epoch, 2));
  const pool = pda(SITE.wrapper, 'curv', keyBytes(curve), le(epoch, 2));
  return {offer, curve, pool, market: pda(SITE.wrapper, 'mrkt', keyBytes(pool), le(number, 8)),
    slot: pda(SITE.register, 'mnts', offer), shareMint: pda(SITE.curve, 'shar', keyBytes(curve), le(0, 2)),
    reserve: pda(SITE.curve, 'escr', keyBytes(curve)), fees: pda(SITE.curve, 'fesc', keyBytes(curve))};
}

function record(owner, length, magic, keys = [], numbers = []) {
  const data = Buffer.alloc(length);
  if (typeof magic === 'number') data.writeUInt32LE(magic);
  else data.write(magic);
  for (const [offset, key] of keys) putKey(data, offset, key);
  for (const [offset, value, size = 8] of numbers) le(value, size).copy(data, offset);
  return {owner, data};
}

function world({graduated = false, supply = 1_000n} = {}) {
  const accounts = new Map([
    [SITE.dex, dex()], [PORTFOLIO, portfolio(WALLET)],
    [config, record(SITE.register, 256, 'PUREGCF3', [[88, RELEASE]], [[120, 23n]])],
    [RELEASE, record(SITE.register, 544, 'PUREL004', [[64, SITE.wrapper], [128, FEED], [160, SITE.quoteMint],
      [192, SITE.tokenProgram], [224, SITE.vault], [256, SITE.dex], [288, SITE.core], [320, SITE.adapterProgram], [352, SITE.matcherProgram]])],
    [mintRef, record(FEED, 224, 'PUMREF02', [[16, SITE.mint]], [[9, 1, 1], [72, 81], [96, 123_000_000n], [104, 456_000_000n]])],
  ]);
  const markets = OFFERS.map((terms, i) => {
    const epoch = i;
    const number = BigInt(i + 2);
    const marketId = BigInt(i + 1);
    const at = offerAddresses(terms, epoch, number);
    const mint = record(SOL_TOKEN, 82, '', [], [[36, supply], [44, 6, 1], [45, 1, 1]]);
    const curveLinks = graduated ? [[344, at.pool], [376, RELEASE], [504, at.market]] : [];
    const curve = record(SITE.curve, 648, 'PUCURVE8', [[16, SITE.mint], [48, at.shareMint], [80, at.reserve], [112, at.fees], ...curveLinks],
      [[8, graduated ? 2 : 0, 1], [12, epoch, 2], [176, terms.target], [184, 4n * terms.target], [192, 4_000n * terms.target - supply],
        [200, supply ? 10_000n : 0n], [208, terms.curveFee], [216, terms.tradingFee], [496, 19]]);
    at.offer.copy(curve.data, 576);
    accounts.set(at.curve, curve);
    accounts.set(at.shareMint, mint);
    const userShares = ata(at.shareMint);
    accounts.set(userShares, record(SOL_TOKEN, 165, '', [[0, at.shareMint], [32, WALLET]], [[64, supply], [108, 1, 1]]));
    const maker = address(60 + i);
    const ceiling = BigInt(4 + i) * 1_000_000n;
    if (graduated) {
      accounts.set(at.pool, record(SITE.wrapper, 640, 'PUPOOL03', [[16, SITE.mint], [48, at.curve], [80, at.shareMint], [112, at.market],
        [144, maker], [176, address(75 + i)], [272, mintRef], [432, RELEASE]],
      [[12, epoch, 2], [464, marketId], [480, 123n], [488, number]]));
      accounts.set(at.market, record(SITE.core, 456, 0x50544b4d, [[16, SITE.dex], [144, at.pool]],
        [[8, marketId], [232, terms.tradingFee], [248, ceiling], [280, 2_500_000n], [264, 10_000n],
          [320, 100n], [328, 100n], [336, 100n], [344, 100n]]));
      accounts.set(maker, portfolio(at.pool));
      const {data} = accounts.get(PORTFOLIO);
      const leg = 136 + i * 96;
      data[leg] = 1;
      data[leg + 1] = 1;
      data.writeBigUInt64LE(marketId, leg + 8);
      putKey(data, leg + 16, at.market);
      data.writeBigUInt64LE(100n, leg + 48);
    }
    return {...at, epoch, marketId, terms, ceiling, userShares};
  });
  const rpc = connection(accounts);
  rpc.getProgramAccounts = async (program, [size, field]) => [...accounts]
    .filter(([, account]) => account.owner === program && account.data.length === size.dataSize
      && account.data.subarray(field.memcmp.offset, field.memcmp.offset + 32).equals(keyBytes(field.memcmp.bytes)))
    .map(([pubkey, account]) => ({pubkey, account}));
  const node = nodeOf(rpc, {note: () => {}});
  const simulate = node.simulate;
  node.simulate = (instructions, wallet, addresses) => {
    const trade = instructions.find(ix => ix.programId === SITE.core && ix.data[0] === 23);
    if (!trade) return simulate(instructions, wallet, addresses);
    const data = Buffer.from(accounts.get(PORTFOLIO).data);
    for (let at = 1; at < trade.data.length; at += 18) {
      if (trade.data.readBigUInt64LE(at + 2) === 0n) continue;
      const selected = trade.keys[7 + (at - 1) / 18].pubkey;
      const i = markets.findIndex(market => market.market === selected);
      data.writeBigUInt64LE(99n, 136 + i * 96 + 48);
    }
    return {code: null, accounts: [data]};
  };
  return {accounts, markets, node, rpc};
}

// Reads a legacy wire message using its header, short vectors, key table and instruction indices.
function decodeMessage(message) {
  let at = 3;
  const byte = () => message.readUInt8(at++);
  const count = () => {
    let value = 0;
    let shift = 0;
    for (let part = byte();; part = byte()) {
      value |= (part & 127) << shift;
      if (part < 128) return value;
      shift += 7;
    }
  };
  const take = size => message.subarray(at, at += size);
  const keys = Array.from({length: count()}, () => take(32));
  take(32);
  const instructions = Array.from({length: count()}, () => {
    const program = keys[byte()];
    const accounts = Array.from({length: count()}, () => keys[byte()]);
    return {program, accounts, data: take(count())};
  });
  assert.equal(at, message.length);
  return instructions;
}

const fromMessage = (instructions, program) => {
  const {message} = compileLegacy(instructions, WALLET, address(99));
  assert.equal(message[0], 1);
  const matching = decodeMessage(message).filter(ix => ix.program.equals(keyBytes(program)));
  assert.equal(matching.length, 1);
  return matching[0];
};
const shownTerms = (summary, market) => {
  assert.deepEqual([summary.coin, summary.curve, summary.epoch, summary.targetUsdcBaseUnits, summary.curveFeeBps, summary.tradingFeeBps],
    [SITE.mint, market.curve, market.epoch, market.terms.target, market.terms.curveFee, market.terms.tradingFee]);
};

test('opening, purchase and sale wire messages name their terms, limits and destinations for each offer', async () => {
  const {markets, node} = world();
  const userQuote = address(65);
  for (const market of markets) {
    const {epoch, terms, userShares} = market;
    const site = {...COIN, terms, epoch};
    const ix = open(site, {coin: SITE.mint, epoch, ...terms, payer: WALLET, rentBase: 1n, rentPerByte: 2n, slotFund: 3n});
    const opening = fromMessage([ix], SITE.curve);
    assert.deepEqual(opening.data, Buffer.concat([Buffer.of(0), keyBytes(SITE.mint), le(epoch, 2), le(1, 8), le(2, 8), le(3, 8),
      le(terms.target, 8), le(terms.curveFee, 2), le(terms.tradingFee, 2)]));
    assert.deepEqual([0, 1, 2, 3, 4, 8, 9, 11].map(i => opening.accounts[i]),
      [WALLET, market.curve, market.shareMint, market.reserve, market.fees, config, market.slot, SITE.mint].map(keyBytes));
    const described = (await describe(site, {}, [ix])).summary[0];
    shownTerms(described, market);
    assert.deepEqual([described.payer, described.shareMint, described.reserveEscrow, described.feeEscrow],
      [WALLET, market.shareMint, market.reserve, market.fees]);
    const args = {market: market.curve, userQuote, userShares};
    const bought = await transaction(COIN, node, WALLET, 'buy', {...args, net: 11_000n, maxSpend: 18_000n, minShares: 25n});
    const purchase = fromMessage(bought.instructions, SITE.curve);
    assert.deepEqual(purchase.data, Buffer.concat([Buffer.of(2), le(11_000, 8), le(18_000, 8), le(25, 8), le(epoch, 2), le(19, 8)]));
    const expected = [WALLET, market.curve, market.shareMint, userShares, SITE.quoteMint, market.reserve, userQuote, market.fees, SITE.tokenProgram];
    assert.deepEqual(purchase.accounts, [...expected, config].map(keyBytes));
    const buySummary = bought.summary.at(-1);
    shownTerms(buySummary, market);
    assert.deepEqual([buySummary.usdcBaseUnits, buySummary.mostUsdcBaseUnits, buySummary.leastShares, buySummary.paidFrom, buySummary.sharesTo],
      [11_000n, 18_000n, 25n, userQuote, userShares]);
    const sold = await transaction(COIN, node, WALLET, 'sell', {...args, shares: 1_000n, minOut: 42n});
    const sale = fromMessage(sold.instructions, SITE.curve);
    assert.deepEqual(sale.data, Buffer.concat([Buffer.of(3), le(1_000, 8), le(42, 8), Buffer.of(0)]));
    assert.deepEqual(sale.accounts, expected.map(keyBytes));
    const sellSummary = sold.summary.at(-1);
    shownTerms(sellSummary, market);
    assert.deepEqual([sellSummary.shares, sellSummary.leastUsdcBaseUnits, sellSummary.from, sellSummary.paidTo], [1_000n, 42n, userShares, userQuote]);
  }
});

test('buy requires all three values and uses the head version for an empty curve', async () => {
  const {markets: [market], node} = world({supply: 0n});
  const args = {market: market.curve, net: 11_000n, maxSpend: 18_000n, minShares: 25n};
  for (const limit of ['net', 'maxSpend', 'minShares']) {
    await assert.rejects(transaction(COIN, node, WALLET, 'buy', {...args, [limit]: undefined}), /--net, --max-spend and --min-shares/);
  }
  await assert.rejects(transaction(COIN, node, WALLET, 'buy', {...args, maxSpend: 1n}), /outside --max-spend or --min-shares/);
  await assert.rejects(transaction(COIN, node, WALLET, 'buy', {...args, minShares: 99_999_999n}), /outside --max-spend or --min-shares/);
  const {instructions, summary} = await transaction(COIN, node, WALLET, 'buy', args);
  assert.equal(fromMessage(instructions, SITE.curve).data.readBigUInt64LE(27), 23n);
  assert.equal(summary.at(-1).releaseVersion, 23n);
});

test('all market-scoped commands refuse the coin alone when two markets exist', async () => {
  const {markets, node} = world({graduated: true});
  for (const command of ['buy', 'sell', 'reopen', 'redeem', 'request-redeem', 'request-deposit', 'execute', 'cancel', 'collect', 'claim',
    'close', 'clear', 'wind-down', 'resolve', 'settle-fees', 'settle-locked', 'collect-locked']) {
    await assert.rejects(exitInstructions(COIN, node, WALLET, command), error => {
      assert.match(error.message, /several markets; name one with --market/);
      for (const {curve, pool, market} of markets) for (const key of [curve, pool, market]) assert.ok(error.message.includes(key));
      return true;
    });
  }
  await assert.rejects(exitInstructions(COIN, node, WALLET, 'claim', {market: address(88)}), /no single market/);
});

test('a configured offer selects one curve, and a coin-only site resolves a single listed curve', async () => {
  const {accounts, markets: [first, second], node} = world();
  const options = {shares: 1_000n, minOut: 1n};
  const configured = await transaction({...COIN, terms: second.terms, epoch: second.epoch}, node, WALLET, 'sell', options);
  assert.equal(configured.summary.at(-1).curve, second.curve);
  accounts.delete(second.curve);
  const only = await transaction(COIN, node, WALLET, 'sell', options);
  assert.equal(only.summary.at(-1).curve, first.curve);
});

test('redemption, claims and closing resolve the selected pool and one Core order', async () => {
  const {markets, node} = world({graduated: true});
  for (const selected of markets) {
    const other = markets.find(row => row !== selected);
    const redeem = await transaction(COIN, node, WALLET, 'redeem', {market: selected.pool, shares: 3n, minOut: 1n});
    assert.deepEqual(redeem.instructions.at(-1).keys.slice(1, 4).map(({pubkey}) => pubkey), [selected.pool, selected.shareMint, selected.market]);
    assert.equal(redeem.summary.at(-1).pool, selected.pool);
    const requested = await transaction(COIN, node, WALLET, 'request-redeem', {
      market: selected.curve, shares: 3n, minOut: 1n, maxForfeit: 0n, nonce: 0});
    assert.equal(requested.instructions.at(-1).keys[1].pubkey, selected.pool);
    assert.equal(requested.summary.at(-1).pool, selected.pool);
    const claim = await transaction(COIN, node, WALLET, 'claim', {market: selected.market, portfolio: PORTFOLIO});
    assert.equal(claim.instructions.at(-1).keys[0].pubkey, selected.market);
    assert.equal(claim.instructions.at(-1).data[1], selected.epoch);
    assert.equal(claim.summary.at(-1).market, selected.market);
    const close = await transaction(COIN, node, WALLET, 'close', {market: selected.market, portfolio: PORTFOLIO, amount: 1n, limit: 500n});
    const trade = close.instructions.find(ix => ix.programId === SITE.core && ix.data[0] === 23);
    assert.equal(trade.data.readBigUInt64LE(3 + 18 * selected.epoch), 1n);
    assert.equal(trade.data.readBigUInt64LE(3 + 18 * other.epoch), 0n);
    assert.deepEqual(close.summary.find(step => step.orders).orders, [{market: selected.market, side: 'sells', contracts: 1n, worstPrice: 500n}]);
  }
});

test('collection uses the selected pool even when both pools have the same request nonce', async () => {
  const {accounts, markets, node} = world({graduated: true});
  const nonce = 8;
  for (const [i, market] of markets.entries()) {
    const request = pda(SITE.wrapper, 'lprq', keyBytes(market.pool), keyBytes(WALLET), le(nonce, 4));
    accounts.set(request, record(SITE.wrapper, 208, 'PULPRQ02', [[16, market.pool], [48, WALLET]], [
      [10, 4, 1], [11, 3, 1], [12, nonce, 4], [184, BigInt(i + 100)]]));
  }
  for (const [i, market] of markets.entries()) {
    const collected = await transaction(COIN, node, WALLET, 'collect', {market: market.pool, nonce});
    assert.equal(collected.instructions.at(-1).keys[1].pubkey, market.pool);
    assert.equal(collected.summary.at(-1).usdcBaseUnits, BigInt(i + 100));
  }
});

test('market inventory joins both record types and compares active ceiling notional with one coin depth', async () => {
  const {accounts, markets, node, rpc} = world({graduated: true});
  const result = await marketsOf(COIN, node);
  assert.equal(result.coin, SITE.mint);
  assert.equal(result.totalCeilingUsdcBaseUnits, 22_500_000n);
  assert.equal(result.depthUsdcBaseUnits, 579_000_000n);
  assert.equal(result.depthPostedSlot, 81n);
  assert.equal(result.markets.length, markets.length);
  for (const {curve, pool, market, terms, ceiling} of markets) {
    const row = result.markets.find(entry => entry.curve === curve);
    assert.deepEqual([row.pool, row.market, row.terms, row.ceilingContracts, row.marketState], [pool, market, terms, ceiling, 'active']);
  }
  const list = rpc.getProgramAccounts;
  rpc.getProgramAccounts = async (...args) => (await list(...args)).filter(({pubkey}) => ![markets[0].curve, markets[1].pool].includes(pubkey));
  assert.deepEqual(await marketsOf(COIN, node), result);
  accounts.get(markets[0].market).data[4] = 2;
  accounts.get(markets[1].market).data.writeBigUInt64LE(100n, 8);
  const ended = await marketsOf(COIN, node);
  assert.equal(ended.totalCeilingUsdcBaseUnits, 0n);
  assert.equal(ended.markets.find(row => row.curve === markets[1].curve).marketState, 'gone');
  await assert.rejects(transaction(COIN, node, WALLET, 'claim', {market: markets[1].pool, portfolio: PORTFOLIO}), /no readable Core market/);
});

test('the inventory lists funding curves before pools exist and reports coin depth when available', async () => {
  const {accounts, markets, node} = world();
  const result = await marketsOf(COIN, node);
  assert.equal(result.totalCeilingUsdcBaseUnits, 0n);
  assert.deepEqual(result.markets.map(row => [row.curve, row.curvePhase, row.pool]).sort(),
    markets.map(row => [row.curve, 'open', null]).sort());
  accounts.delete(mintRef);
  assert.equal((await marketsOf(COIN, node)).depthUsdcBaseUnits, null);
});

test('coin-wide holdings identify both markets and list the portfolio balance once', async () => {
  const {markets, node} = world({graduated: true});
  const rows = await holdings(COIN, node, WALLET);
  assert.deepEqual(rows.filter(row => row.holding === 'position').map(row => [row.curve, row.market]).sort(),
    markets.map(row => [row.curve, row.market]).sort());
  assert.deepEqual(rows.filter(row => row.holding === 'pool shares').map(row => row.curve).sort(), markets.map(row => row.curve).sort());
  assert.equal(rows.filter(row => row.holding === 'free trading money').length, 1);
});

test('the CLI lists both offers without a wallet and simulates a buy of the selected offer', async t => {
  const {markets, rpc} = world();
  const dir = mkdtempSync(join(tmpdir(), 'perpup-markets-'));
  t.after(() => rmSync(dir, {recursive: true, force: true}));
  const configFile = join(dir, 'site.json');
  writeFileSync(configFile, JSON.stringify({...CONFIG, terms: undefined, epoch: undefined}));
  const printed = [];
  const go = (...args) => run([...args, '--config', configFile, '--rpc', 'https://node.invalid'],
    {connectionOf: () => rpc, print: value => printed.push(JSON.parse(value)), note: () => {}});
  assert.equal(await go('markets'), 0);
  assert.equal(printed.pop().markets.length, 2);
  const buyArgs = ['buy', '--wallet', WALLET, '--net', '11000', '--max-spend', '18000', '--min-shares', '25'];
  await assert.rejects(go(...buyArgs), /several markets/);
  assert.equal(await go(...buyArgs, '--market', markets[1].curve), 0);
  const [preview] = printed;
  assert.equal(preview.summary.at(-1).curve, markets[1].curve);
  assert.equal(preview.summary.at(-1).tradingFeeBps, '350');
  assert.equal(preview.sent, false);
  assert.equal(rpc.calls.sent.length, 0);
});
