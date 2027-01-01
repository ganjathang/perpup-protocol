// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

import {withJournal} from './journal.mjs';
import {oracleAuthorityAddress} from './addresses.mjs';
import {ALT_PROGRAM} from './close-table.mjs';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {mkdtempSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {test} from 'node:test';
import {Keypair, compileLegacy, decodeBase58, decodeLookupTable, encodeBase58, findProgramAddress} from '../../../../client/lib/solana.mjs';
import {open, sourceProblem} from './instructions/curve.mjs';
import {nodeOf, parseSite, run} from './exit-cli.mjs';
import {CONFIG as FIXTURE_CONFIG, SITE as FIXTURE_SITE, PORTFOLIO, address, connection, dex, portfolio, sourceRecord} from './exit-fixtures.mjs';
import {COMMANDS, exitInstructions, missingAccounts, transaction} from './exits.mjs';
import * as lp from './instructions/lp.mjs';
import {DLMM_PROGRAM, VENUE, binArrayAddress} from './instructions/price.mjs';
import {UNITS, computeLimit, fits, priorityFee} from './packet.mjs';
import {holdings} from './holdings.mjs';
import {marketsOf, selectMarket} from './markets.mjs';
import {LAYOUTS, STATUS} from './core-accounts.mjs';
import {Incomplete} from './reads.mjs';
import {describe} from './summary.mjs';

const SOL_TOKEN_PROGRAM = 'TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA';
const ASSOCIATED_TOKEN_PROGRAM = 'ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL';
const INSTRUCTION_SYSVAR = 'Sysvar1nstructions1111111111111111111111111';
const SITE = {...FIXTURE_SITE, tokenProgram: SOL_TOKEN_PROGRAM};
const CONFIG = {...FIXTURE_CONFIG, tokenProgram: SOL_TOKEN_PROGRAM};
const WALLET = address(40);
const PRICE = SITE.terms.priceAccount;
const PRICE_PROGRAM = address(44);
const RELEASE = address(43);
const {epoch: _, terms: __, ...COIN} = SITE;
const OFFERS = [SITE.terms, {target: 250_000_000n, curveFee: 170n, tradingFee: 350n, leverage: 2n, priceAccount: address(45), kind: 0n}];
const putKey = (data, offset, key) => decodeBase58(key, 32).copy(data, offset);
const keyBytes = key => decodeBase58(key, 32);
const le = (value, size) => {
  const data = Buffer.alloc(8);
  data.writeBigUInt64LE(BigInt(value));
  return data.subarray(0, size);
};
const pda = (program, tag, ...seeds) => findProgramAddress([Buffer.from(tag), ...seeds], program).address;
const ata = mint => findProgramAddress([WALLET, SOL_TOKEN_PROGRAM, mint].map(keyBytes), ASSOCIATED_TOKEN_PROGRAM).address;
const config = pda(SITE.register, 'rcfg');

function offerAddresses(terms, epoch, number) {
  const offer = createHash('sha256').update('PUOFFER2').update(keyBytes(SITE.mint))
    .update(le(terms.target, 8)).update(le(terms.curveFee, 2)).update(le(terms.tradingFee, 2))
    .update(le(terms.leverage, 1)).update(keyBytes(terms.priceAccount)).update(le(terms.kind, 1)).digest();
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

function world({graduated = false, supply = 1_000n, offers = OFFERS} = {}) {
  const accounts = new Map([
    [SITE.dex, dex()], [PORTFOLIO, portfolio(WALLET)],
    [config, record(SITE.register, 256, 'PUREGCF3', [[88, RELEASE]], [[120, 23n]])],
    [RELEASE, record(SITE.register, 544, 'PUREL004', [[64, SITE.wrapper], [128, PRICE_PROGRAM], [160, SITE.quoteMint],
      [192, SITE.tokenProgram], [224, SITE.vault], [256, SITE.dex], [288, SITE.core], [320, SITE.adapterProgram], [352, SITE.matcherProgram]])],
  ]);
  const markets = offers.map((terms, i) => {
    const epoch = i;
    const number = BigInt(i + 2);
    const marketId = BigInt(i + 1);
    const at = offerAddresses(terms, epoch, number);
    const mint = record(SOL_TOKEN_PROGRAM, 82, '', [], [[36, supply], [44, 6, 1], [45, 1, 1]]);
    const curveLinks = graduated ? [[344, at.pool], [376, RELEASE], [504, at.market]] : [];
    const curve = record(SITE.curve, 688, 'PUCURVE9', [[16, SITE.mint], [48, at.shareMint], [80, at.reserve], [112, at.fees], ...curveLinks],
      [[8, graduated ? 2 : 0, 1], [12, epoch, 2], [176, terms.target], [184, 4n * terms.target], [192, 2_000n * terms.target - supply],
        [200, supply ? 10_000n : 0n], [14, terms.kind, 1], [208, terms.curveFee], [216, terms.tradingFee], [496, 19]]);
    at.offer.copy(curve.data, 576);
    curve.data.writeBigUInt64LE(terms.leverage, 648);
    putKey(curve.data, 656, terms.priceAccount);
    accounts.set(at.curve, curve);
    accounts.set(at.shareMint, mint);
    const userShares = ata(at.shareMint);
    accounts.set(userShares, record(SOL_TOKEN_PROGRAM, 165, '', [[0, at.shareMint], [32, WALLET]], [[64, supply], [108, 1, 1]]));
    const maker = address(60 + i);
    const matcher = address(75 + i);
    const price = terms.priceAccount;
    const feeEscrow = address(83 + i);
    const shareEscrow = address(86 + i);
    const ceiling = BigInt(4 + i) * 1_000_000n;
    if (graduated) {
      accounts.set(at.pool, record(SITE.wrapper, 640, 'PUPOOL03', [[16, SITE.mint], [48, at.curve], [80, at.shareMint], [112, at.market],
        [144, maker], [176, matcher], [240, price], [304, feeEscrow], [400, shareEscrow], [432, RELEASE]],
      [[12, epoch, 2], [464, marketId], [480, 123n], [488, number]]));
      accounts.set(at.market, record(SITE.core, 456, 0x50544b4d, [[16, SITE.dex], [144, at.pool]],
        [[8, marketId], [232, terms.tradingFee], [248, ceiling], [280, 2_500_000n], [264, 10_000n],
          [320, 100n], [328, 100n], [336, 100n], [344, 100n]]));
      // The coin's pool shows the price of the mark.
      accounts.set(price, record(PRICE_PROGRAM, 304, '', [], [[216, 2_500_000n]]));
      accounts.set(maker, portfolio(at.pool));
      const {data} = accounts.get(PORTFOLIO);
      const leg = 136 + i * 96;
      data[leg] = 1;
      data[leg + 1] = 1;
      data.writeBigUInt64LE(marketId, leg + 8);
      putKey(data, leg + 16, at.market);
      data.writeBigUInt64LE(100n, leg + 48);
    }
    return {...at, epoch, number, marketId, terms, ceiling, userShares, maker, matcher, price, feeEscrow, shareEscrow};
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
    return {code: null, accounts: addresses.map(key => (key === PORTFOLIO ? data : accounts.get(key).data))};
  };
  return {accounts, markets, node, rpc};
}

// Reads a legacy wire message using its header, short vectors, key table and instruction indices.
function decodeMessage(message) {
  const [signatures, readonlySigners, readonlyUnsigned] = message;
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
  const meta = i => ({address: keys[i], signer: i < signatures,
    writable: i < signatures ? i < signatures - readonlySigners : i < keys.length - readonlyUnsigned});
  take(32);
  const instructions = Array.from({length: count()}, () => {
    const program = keys[byte()];
    const metas = Array.from({length: count()}, () => meta(byte()));
    return {program, metas, accounts: metas.map(account => account.address), data: take(count())};
  });
  assert.equal(at, message.length);
  return instructions;
}

const fromMessage = (instructions, program, opcode) => {
  const {message} = compileLegacy(instructions, WALLET, address(99));
  assert.equal(message[0], 1);
  const matching = decodeMessage(message).filter(ix => ix.program.equals(keyBytes(program)) && (opcode === undefined || ix.data[0] === opcode));
  assert.equal(matching.length, 1);
  return matching[0];
};
function wireFlags(ix, signers, writable) {
  const indexes = flag => ix.metas.flatMap((meta, i) => meta[flag] ? [i] : []);
  assert.deepEqual(indexes('signer'), signers);
  assert.deepEqual(indexes('writable'), writable);
}

/** A pool with money and a position, `size` times the smallest figures: the least reserve is 1.025642 USDC. */
function fundPosition(accounts, selected, contracts, size = 1n) {
  const rawBasis = contracts * size;
  const {market, marketId, maker} = selected;
  const core = accounts.get(market).data;
  // The pool holds all that is open, and the market's ceiling holds nothing back: what stays is four times the position.
  for (const at of [320, 328, 336, 344]) core.writeBigUInt64LE(rawBasis, at);
  core.writeBigUInt64LE(0n, 248);
  const data = accounts.get(maker).data;
  for (const [at, amount] of [[104, 2_400n * size], [112, 100n * size], [128, 250n * size], [144, marketId], [184, rawBasis]]) {
    data.writeBigUInt64LE(amount, at);
  }
  data[136] = data[137] = 1;
  putKey(data, 152, market);
  lookable(accounts, selected);
}

const PRICE_MAGIC = createHash('sha256').update('account:PriceUpdateV2').digest().subarray(0, 8);
/** The market has its Adapter, and its price record a pool that the node can look at. `hop`: a second pool between. */
function lookable(accounts, {market, price, epoch}, hop = false) {
  const adapter = address(100 + epoch);
  putKey(accounts.get(market).data, 48, oracleAuthorityAddress(SITE.adapterProgram, adapter));
  accounts.set(adapter, record(SITE.adapterProgram, 464, 0x5044414f, [[40, market], [72, price]]));
  const {data} = accounts.get(price);
  PRICE_MAGIC.copy(data);
  data[8] = hop ? 1 : 0;
  for (const [i, at] of [136, 168].slice(0, hop ? 2 : 1).entries()) {
    const source = address(110 + 10 * epoch + 4 * i);
    putKey(data, at, source);
    accounts.set(source, record(address(109), 752, '', [336, 368, 464].map((offset, n) => [offset, address(111 + 10 * epoch + 4 * i + n)])));
  }
}
const shownTerms = (summary, market) => {
  assert.deepEqual([summary.coin, summary.curve, summary.epoch, summary.targetUsdcBaseUnits, summary.curveFeeBps, summary.tradingFeeBps],
    [SITE.mint, market.curve, market.epoch, market.terms.target, market.terms.curveFee, market.terms.tradingFee]);
};

const SOURCE_PROGRAM = address(66);
const priceRecord = at => sourceRecord(at, SITE.mint, SOURCE_PROGRAM);

test('a curve opens only on a finished price account of its coin, and the reason is named', () => {
  const priceAccount = address(42);
  const asked = {priceProgram: SOURCE_PROGRAM, priceAccount, coin: SITE.mint};
  const finished = priceRecord(priceAccount);
  assert.equal(sourceProblem(finished, asked), null);
  const changed = (at, value) => {
    const data = Buffer.from(finished.data);
    data[at] ^= value;
    return {...finished, data};
  };
  for (const [source, reason] of [[null, /does not exist yet/], [{...finished, data: Buffer.alloc(0)}, /does not exist yet/],
    [{...finished, address: address(43)}, /not the price account of these terms/], [{...finished, owner: SITE.curve}, /not one of/],
    [{...finished, data: finished.data.subarray(1)}, /not one of/], [{...finished, data: Buffer.alloc(304)}, /not finished/],
    ...[40, 89, 109, 117, 288].map(at => [changed(at, 1), /other parameters/]), [changed(41, 1), /another coin/]]) {
    assert.match(sourceProblem(source, asked), reason);
    assert.throws(() => open({...COIN, priceProgram: SOURCE_PROGRAM}, {coin: SITE.mint, epoch: 0, target: 500_000_000n,
      curveFee: 95n, tradingFee: 25n, leverage: 3n, kind: 0n, priceAccount, source, payer: WALLET, rentBase: 1n, rentPerByte: 2n,
      slotFund: 3n}), reason);
  }
});

test('no curve is opened on a price account whose number a market cannot start with', () => {
  const priceAccount = address(42);
  const asked = {priceProgram: SOURCE_PROGRAM, priceAccount, coin: SITE.mint};
  const finished = priceRecord(priceAccount);
  const keeping = price => {
    const data = Buffer.from(finished.data);
    data.writeBigUInt64LE(price, 73);
    return {...finished, data};
  };
  // A record keeps no price until its first look; one in the policy's range is what a market takes.
  for (const price of [0n, 10_000_000n, 100_000_000n, 999_999_999n]) assert.equal(sourceProblem(keeping(price), asked), null, String(price));
  for (const price of [1n, 9_999_999n, 1_000_000_000n, 10n ** 12n]) {
    assert.match(sourceProblem(keeping(price), asked), /cannot start/, String(price));
    assert.throws(() => open({...COIN, priceProgram: SOURCE_PROGRAM}, {coin: SITE.mint, epoch: 0, target: 500_000_000n,
      curveFee: 95n, tradingFee: 25n, leverage: 3n, kind: 0n, priceAccount, source: keeping(price), payer: WALLET, rentBase: 1n,
      rentPerByte: 2n, slotFund: 3n}), /cannot start/);
  }
});

test('opening, purchase and sale wire messages name their terms, limits and destinations for each offer', async () => {
  const {markets, node} = world();
  const userQuote = address(65);
  for (const market of markets) {
    const {epoch, terms, userShares} = market;
    const site = {...COIN, terms, epoch, priceProgram: SOURCE_PROGRAM};
    const source = priceRecord(terms.priceAccount);
    const ix = open(site, {coin: SITE.mint, epoch, ...terms, source, payer: WALLET, rentBase: 1n, rentPerByte: 2n, slotFund: 3n});
    const opening = fromMessage([ix], SITE.curve);
    assert.deepEqual(opening.data, Buffer.concat([Buffer.of(0), keyBytes(SITE.mint), le(epoch, 2), le(1, 8), le(2, 8), le(3, 8),
      le(terms.target, 8), le(terms.curveFee, 2), le(terms.tradingFee, 2), le(terms.leverage, 1), keyBytes(terms.priceAccount), le(0, 1)]));
    assert.deepEqual([0, 1, 2, 3, 4, 8, 9, 11].map(i => opening.accounts[i]),
      [WALLET, market.curve, market.shareMint, market.reserve, market.fees, config, market.slot, SITE.mint].map(keyBytes));
    wireFlags(opening, [0], [0, 1, 2, 3, 4, 9]);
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
    wireFlags(purchase, [0], [0, 1, 2, 3, 5, 6, 7]);
    const buySummary = bought.summary.at(-1);
    shownTerms(buySummary, market);
    assert.deepEqual([buySummary.usdcBaseUnits, buySummary.mostUsdcBaseUnits, buySummary.leastShares, buySummary.paidFrom, buySummary.sharesTo],
      [11_000n, 18_000n, 25n, userQuote, userShares]);
    const sold = await transaction(COIN, node, WALLET, 'sell', {...args, shares: 1_000n, minOut: 42n});
    const sale = fromMessage(sold.instructions, SITE.curve);
    assert.deepEqual(sale.data, Buffer.concat([Buffer.of(3), le(1_000, 8), le(42, 8), Buffer.of(0)]));
    assert.deepEqual(sale.accounts, expected.map(keyBytes));
    wireFlags(sale, [0], [0, 1, 2, 3, 5, 6, 7]);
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

test('redemption, claim and closing wire messages bind the selected market and its accounts', async () => {
  const {accounts, markets, node} = world({graduated: true});
  for (const selected of markets) {
    const {epoch, market, pool, shareMint, maker, matcher, price, feeEscrow, userShares} = selected;
    accounts.get(market).data[4] = 2;
    const redeem = await transaction(COIN, node, WALLET, 'redeem', {market: selected.pool, shares: 3n, minOut: 1n});
    const redemption = fromMessage(redeem.instructions, SITE.wrapper);
    const reward = pda(SITE.wrapper, 'rwrd', keyBytes(pool));
    assert.deepEqual(redemption.accounts, [WALLET, pool, shareMint, market, maker, price, reward, feeEscrow, SITE.dex, SITE.vault,
      SITE.quoteMint, SOL_TOKEN_PROGRAM, SITE.core, userShares, ata(SITE.quoteMint)].map(keyBytes));
    assert.deepEqual(redemption.data, Buffer.concat([Buffer.of(7), le(3, 8), le(1, 8), Buffer.of(0)]));
    wireFlags(redemption, [0], [0, 1, 2, 3, 4, 7, 9, 13, 14]);
    assert.equal(redeem.summary.at(-1).pool, selected.pool);
    const claim = await transaction(COIN, node, WALLET, 'claim', {market: selected.market, portfolio: PORTFOLIO});
    const claimed = fromMessage(claim.instructions, SITE.core);
    assert.deepEqual(claimed.accounts, [market, PORTFOLIO].map(keyBytes));
    assert.deepEqual(claimed.data, Buffer.of(17, epoch));
    wireFlags(claimed, [], [0, 1]);
    assert.equal(claim.summary.at(-1).market, selected.market);
    accounts.get(market).data[4] = 0;
    const close = await transaction(COIN, node, WALLET, 'close', {market: selected.market, portfolio: PORTFOLIO, amount: 1n, limit: 500n});
    const trade = fromMessage(close.instructions, SITE.core, 23);
    assert.deepEqual(trade.accounts, [SITE.dex, PORTFOLIO, WALLET, maker, SITE.matcherProgram, matcher,
      INSTRUCTION_SYSVAR, ...markets.map(row => row.market)].map(keyBytes));
    const order = Buffer.concat([Buffer.of(1, 0), le(1, 8), le(500, 8)]);
    assert.deepEqual(trade.data, Buffer.concat([Buffer.of(23), ...markets.map(row => row === selected ? order : Buffer.alloc(18))]));
    wireFlags(trade, [2], [1, 2, 3, 5, 7, 8]);
    const {message} = compileLegacy(close.instructions, WALLET, address(99));
    const fills = decodeMessage(message);
    const fill = fills.findIndex(ix => ix.program.equals(keyBytes(SITE.core)) && ix.data[0] === 23);
    for (const [offset, mask, contracts] of [[-1, 0x81, 100n], [1, 0x89, 99n]]) {
      const check = fills[fill + offset];
      assert.deepEqual(check.program, keyBytes(SITE.wrapper));
      assert.deepEqual(check.accounts, [PORTFOLIO, market].map(keyBytes));
      assert.deepEqual(check.data.subarray(0, 19), Buffer.concat([Buffer.of(17, mask), le(selected.marketId, 8), Buffer.of(1), le(contracts, 8)]));
      assert.equal(check.data.readBigUInt64LE(43), contracts);
      wireFlags(check, [], [0, 1]);
    }
    assert.deepEqual(close.summary.find(step => step.orders).orders, [{market: selected.market, side: 'sells', contracts: 1n, worstPrice: 500n}]);
  }
});

test('current request bytes bind both redemption modes and their limits to each market of one coin', async () => {
  const {accounts, markets, node} = world({graduated: true});
  const nonce = 0x01020304;
  const maxForfeit = 27n;
  for (const [i, selected] of markets.entries()) {
    const {curve, pool, market, userShares, shareMint, shareEscrow} = selected;
    fundPosition(accounts, selected, i === 0 ? 200n : 160n, 1_000n);
    const requestKey = pda(SITE.wrapper, 'lprq', keyBytes(pool), keyBytes(WALLET), le(nonce, 4));
    const partial = i === 0 ? [200n, 400n, 499_000n, 1_000n] : [360n, 240n, 898_200n, 1_800n];
    for (const [flags, shares, minOut, expected] of [
      [0, 150n, 250_000n, [150n, 0n, 374_250n, 750n]],
      [0, 600n, 1_000_000n, [0n, 600n, 0n, 0n]],
      [2, 600n, 1_000_000n, partial],
      [2, 600n, 2_000_000n, [0n, 600n, 0n, 0n]],
    ]) {
      const {instructions, summary, funding} = await transaction(COIN, node, WALLET, 'request-redeem',
        {market: curve, shares, minOut, maxForfeit, nonce, flags});
      const request = fromMessage(instructions, SITE.wrapper);
      assert.deepEqual(request.data, Buffer.concat([Buffer.of(16), le(shares, 8), le(minOut, 8), Buffer.of(flags ?? 0),
        le(nonce, 4), le(maxForfeit, 8), le(672_000, 8)]));
      assert.deepEqual(request.accounts, [WALLET, pool, market, shareEscrow, requestKey, userShares,
        ata(SITE.quoteMint), shareMint, SOL_TOKEN_PROGRAM, '11111111111111111111111111111111'].map(keyBytes));
      // Creating the associated USDC account makes it writable across the message.
      wireFlags(request, [0], [0, 1, 3, 4, 5, 6]);
      const shown = summary.at(-1);
      assert.deepEqual([shown.coin, shown.curve, shown.pool, shown.market, shown.request], [SITE.mint, curve, pool, market, requestKey]);
      assert.deepEqual([shown.shares, shown.burnedAtMostShares, shown.flags], [shares, shares, flags ?? 0]);
      assert.deepEqual(shown.forAllRequestedShares, {leastUsdcBaseUnits: minOut, mostUnpaidGainGivenUpUsdcBaseUnits: maxForfeit});
      assert.equal(shown.redemptionMode, flags === 2 ? 'take what is free' : 'in full or nothing');
      assert.equal(shown.exitFeeBps, 20n);
      const {sharesBurned, sharesKept, paymentUsdcBaseUnits, exitFeeUsdcBaseUnits} = shown.atCurrentMark;
      assert.deepEqual([sharesBurned, sharesKept, paymentUsdcBaseUnits, exitFeeUsdcBaseUnits], expected);
      assert.deepEqual(funding.find(account => account.for === 'request'), {for: 'request', lamports: 672_000n});
      assert.equal(funding.some(account => account.for === 'lot'), false);
    }
    await assert.rejects(transaction(COIN, node, WALLET, 'request-redeem',
      {market, shares: 1n, minOut: 0n, maxForfeit, nonce, lot: 0}), /no lots/);
  }
  const rows = (await holdings(COIN, node, WALLET)).filter(row => row.holding === 'pool shares');
  assert.equal(rows.length, 2);
  for (const [i, {curve, pool, market}] of markets.entries()) {
    const row = rows.find(row => row.market === market);
    assert.deepEqual([row.pool, row.curve], [pool, curve]);
    assert.deepEqual(row.liquidity, {freeUsdcBaseUnits: i === 0 ? 500_000n : 900_000n, reservedUsdcBaseUnits: i === 0 ? 2_000_000n : 1_600_000n,
      poolEquityUsdcBaseUnits: 2_500_000n, positionValueUsdcBaseUnits: i === 0 ? 500_000n : 400_000n, markPrice: 2_500_000n});
  }
});

test('execution shows the signed limits for the shares burned and returns all shares when it expires', async () => {
  const {accounts, markets: [other, selected], node} = world({graduated: true});
  const {pool, market, userShares} = selected;
  fundPosition(accounts, selected, 50n, 10_000n);
  const maker = accounts.get(selected.maker).data;
  maker.writeBigUInt64LE(10_000_000n, 104);
  maker.writeBigUInt64LE(0n, 112);
  maker.writeBigUInt64LE(30_000n, 200);
  accounts.get(market).data.writeBigUInt64LE(170_000n, 392);
  const nonce = 8;
  const request = pda(SITE.wrapper, 'lprq', keyBytes(pool), keyBytes(WALLET), le(nonce, 4));
  const pending = record(SITE.wrapper, 208, 'PULPRQ02', [[16, pool], [48, WALLET], [80, ata(SITE.quoteMint)], [112, userShares]],
    [[9, 1, 1], [10, 2, 1], [12, nonce, 4], [144, 1_000n], [152, 9_980_000n], [160, 90n], [200, 30_000n]]);
  accounts.set(request, pending);
  await assert.rejects(transaction(COIN, node, WALLET, 'execute', {market: other.pool, nonce}), /no such request/);
  const args = {market, nonce};
  const {summary} = await transaction(COIN, node, WALLET, 'execute', args);
  const step = summary.at(-1);
  assert.deepEqual([step.coin, step.curve, step.pool, step.market, step.request], [SITE.mint, selected.curve, pool, market, request]);
  assert.deepEqual(step.forAllRequestedShares, {leastUsdcBaseUnits: 9_980_000n, mostUnpaidGainGivenUpUsdcBaseUnits: 30_000n});
  assert.equal(step.leastReceived, undefined);
  assert.equal(step.redemptionMode, 'take what is free');
  assert.deepEqual(step.atCurrentMark, {freeNowUsdcBaseUnits: 5_000_000n, reservedUsdcBaseUnits: 5_000_000n, sharesBurned: 500n, sharesKept: 500n, paymentUsdcBaseUnits: 4_990_000n, exitFeeUsdcBaseUnits: 10_000n,
    unpaidGainGivenUpUsdcBaseUnits: 15_000n, bufferGivenUpUsdcBaseUnits: 85_000n,
    limitsForSharesBurned: {leastUsdcBaseUnits: 4_990_000n, mostUnpaidGainGivenUpUsdcBaseUnits: 15_000n}});

  const returned = {sharesBurned: 0n, sharesKept: 1_000n, paymentUsdcBaseUnits: 0n, exitFeeUsdcBaseUnits: 0n,
    unpaidGainGivenUpUsdcBaseUnits: 0n, bufferGivenUpUsdcBaseUnits: 0n};
  pending.data.writeBigUInt64LE(9_980_001n, 152);
  const roundsUp = await transaction(COIN, node, WALLET, 'execute', args);
  assert.deepEqual(roundsUp.summary.at(-1).atCurrentMark, {...returned, freeNowUsdcBaseUnits: 5_000_000n, reservedUsdcBaseUnits: 5_000_000n, returnReason: 'minimum missed'});
  pending.data.writeBigUInt64LE(9_980_000n, 152);
  pending.data[10] = 0;
  const fullOnly = (await transaction(COIN, node, WALLET, 'execute', args)).summary.at(-1);
  // The holder's own execution keeps the signed limits, and names both things it can do.
  assert.deepEqual([fullOnly.does, fullOnly.forAllRequestedShares, fullOnly.outcome], ['executes a request',
    {leastUsdcBaseUnits: 9_980_000n, mostUnpaidGainGivenUpUsdcBaseUnits: 30_000n},
    'Filled if it can be within the signed limits then, otherwise what you put in comes back.']);
  assert.equal(fullOnly.atCurrentMark.returnReason, 'not all of it is free');
  // With a current price status suggests the execution, and says what it does.
  const shown = record(PRICE_PROGRAM, 304, 0, [], [[93, 100n], [125, 100n], [208, 100n], [216, 2_500_000n]]);
  accounts.get(selected.price).data.copy(shown.data, 136, 136, 168);
  PRICE_MAGIC.copy(shown.data);
  const unpublished = accounts.get(selected.price), clock = node.clock;
  accounts.set(selected.price, shown);
  node.clock = async () => ({slot: 100n, now: 100n});
  const row = (await holdings(COIN, node, WALLET)).find(found => found.request === request);
  assert.equal(row.send, 'execute');
  assert.match(row.waits.reason, /^not all of it is free\. Your execute: Filled if it can be/);
  // The window has 1,500 slots from the request's slot 90. From then on executing only returns the shares.
  for (const [slot, expired] of [[1_589n, false], [1_590n, true]]) {
    shown.data.writeBigUInt64LE(slot, 208);
    node.clock = async () => ({slot, now: 100n});
    const status = (await holdings(COIN, node, WALLET)).find(found => found.request === request);
    const step = (await transaction(COIN, node, WALLET, 'execute', args)).summary.at(-1);
    assert.equal(status.send, 'execute');
    if (expired) {
      assert.deepEqual([status.waits, status.state], [null, 'pricing window expired, anyone can return this request']);
      assert.deepEqual([step.does, step.returns, step.returnReason, step.outcome, step.atCurrentMark],
        ['returns a request', '1000 shares', 'expired', undefined, undefined]);
    } else {
      assert.match(status.waits.reason, /Your execute: Filled if it can be/);
      assert.equal(step.does, 'executes a request');
    }
  }
  node.clock = clock;
  accounts.set(selected.price, unpublished);
  if (!unpublished) accounts.delete(selected.price);
  pending.data[10] = 2;
  maker.writeBigUInt64LE(2_400_000n, 184);
  const nothingFree = (await transaction(COIN, node, WALLET, 'execute', args)).summary.at(-1);
  assert.deepEqual(nothingFree.atCurrentMark, {...returned, freeNowUsdcBaseUnits: 0n, reservedUsdcBaseUnits: 19_980_000n, returnReason: 'nothing free'});
  node.clock = async () => ({slot: 1_590n, now: 0n});
  const expired = (await transaction(COIN, node, WALLET, 'execute', args)).summary.at(-1);
  assert.deepEqual([expired.returns, expired.returnReason, expired.forAllRequestedShares, expired.atCurrentMark],
    ['1000 shares', 'expired', undefined, undefined]);
  accounts.get(market).data[4] = 1;
  node.clock = async () => ({slot: 100n, now: 0n});
  const ended = (await transaction(COIN, node, WALLET, 'execute', args)).summary.at(-1);
  assert.deepEqual([ended.returns, ended.returnReason, ended.forAllRequestedShares], ['1000 shares', 'market ended', undefined]);
});

test('deposit execution shows the share minimum only while the request can be priced', async () => {
  const {accounts, markets: [selected], node} = world({graduated: true});
  const {pool, market, userShares, maker} = selected;
  accounts.get(maker).data.writeBigUInt64LE(1_000n, 104);
  const nonce = 8;
  const quote = ata(SITE.quoteMint);
  const request = pda(SITE.wrapper, 'lprq', keyBytes(pool), keyBytes(WALLET), le(nonce, 4));
  const pending = record(SITE.wrapper, 208, 'PULPRQ02', [[16, pool], [48, WALLET], [80, quote], [112, userShares]],
    [[12, nonce, 4], [144, 777n], [152, 700n], [160, 90n], [200, 2n]]);
  accounts.set(request, pending);
  const execute = async () => (await transaction(COIN, node, WALLET, 'execute', {market, nonce})).summary.at(-1);

  node.clock = async () => ({slot: 1_589n, now: 0n});
  const active = await execute();
  assert.equal(active.outcome, 'At least 700 shares, max loss 2 USDC base units, or the deposit back.');
  assert.deepEqual(active.atCurrentMark, {sharesMinted: 777n, costUsdcBaseUnits: 777n, returnedUsdcBaseUnits: 0n, lossOnLeavingAtOnceUsdcBaseUnits: 2n});
  pending.data.writeBigUInt64LE(1n, 200);
  assert.deepEqual((await execute()).atCurrentMark, {sharesMinted: 0n, costUsdcBaseUnits: 0n, returnedUsdcBaseUnits: 777n,
    lossOnLeavingAtOnceUsdcBaseUnits: 2n, returnReason: 'leaving at once costs more than signed'});
  pending.data.writeBigUInt64LE(2n, 200);
  pending.data.writeBigUInt64LE(778n, 152);
  assert.deepEqual((await execute()).atCurrentMark,
    {sharesMinted: 0n, costUsdcBaseUnits: 0n, returnedUsdcBaseUnits: 777n, returnReason: 'minimum missed'});

  node.clock = async () => ({slot: 1_590n, now: 0n});
  const expired = await execute();
  accounts.delete(market);
  node.clock = async () => ({slot: 100n, now: 0n});
  const ended = await transaction(COIN, node, WALLET, 'execute', {market: pool, nonce});
  for (const [step, reason] of [[expired, 'expired'], [ended.summary.at(-1), 'market ended']]) {
    assert.deepEqual([step.returns, step.returnReason, step.usdcTo], ['777 USDC base units', reason, quote]);
    assert.deepEqual([step.outcome, step.leastReceived, step.atCurrentMark], [undefined, undefined, undefined]);
  }
});

test('redemption previews name unpaid gain and buffer left by the last shares, even without a minimum', async t => {
  const {accounts, markets: [selected], node, rpc} = world({graduated: true});
  const {pool, market, userShares, maker} = selected;
  accounts.get(maker).data.writeBigUInt64LE(1_000n, 104);
  accounts.get(market).data.writeBigUInt64LE(17n, 392);
  // Nothing is open in the market, so all of the pool is free.
  for (const at of [320, 328, 336, 344]) accounts.get(market).data.writeBigUInt64LE(0n, at);
  const nonce = 8;
  const args = {market, nonce, shares: 1_000n, minOut: 1_000n, maxForfeit: 0n};
  const ask = await transaction(COIN, node, WALLET, 'request-redeem', args);
  const request = ask.summary.at(-1).request;
  accounts.set(request, record(SITE.wrapper, 208, 'PULPRQ02', [[16, pool], [48, WALLET], [80, ata(SITE.quoteMint)], [112, userShares]],
    [[9, 1, 1], [12, nonce, 4], [144, args.shares], [152, args.minOut], [160, 90n]]));
  const execute = await transaction(COIN, node, WALLET, 'execute', {market, nonce});
  for (const {summary} of [ask, execute]) {
    const preview = summary.at(-1).atCurrentMark;
    assert.deepEqual([preview.sharesBurned, preview.bufferGivenUpUsdcBaseUnits, preview.exitFeeUsdcBaseUnits], [1_000n, 17n, 0n]);
    assert.equal(preview.sharesToKeep, 17n);
  }
  const kept = await transaction(COIN, node, WALLET, 'request-redeem', {...args, shares: 999n, minOut: 0n});
  assert.equal(kept.summary.at(-1).atCurrentMark.sharesToKeep, undefined);
  // Without named limits the request signs them from the slippage, taking what is free.
  const unnamed = await transaction(COIN, node, WALLET, 'request-redeem', {market, nonce, shares: 1_000n});
  const signed = unnamed.summary.at(-1);
  const {leastUsdcBaseUnits: least, mostUnpaidGainGivenUpUsdcBaseUnits: most} = signed.forAllRequestedShares;
  const paid = signed.atCurrentMark.paymentUsdcBaseUnits;
  assert.deepEqual([signed.flags, least, most], [2, (paid * 99n + 99n) / 100n, paid * 3n / 100n]);
  await assert.rejects(transaction(COIN, node, WALLET, 'request-redeem', {market, nonce, shares: 1_000n, minOut: 1n, maxForfeit: 1n, slippage: '1'}),
    /not both/);
  // No more than 100 percent, for either request.
  for (const slippage of ['100.01', '101', '999']) {
    await assert.rejects(transaction(COIN, node, WALLET, 'request-redeem', {market, nonce, shares: 1_000n, slippage}), /at most 100/);
    await assert.rejects(transaction(COIN, node, WALLET, 'request-deposit', {market, nonce, amount: 1_000n, slippage}), /at most 100/);
  }
  for (const [command, named] of [['request-redeem', {shares: 1_000n}], ['request-deposit', {amount: 1_000n}]]) {
    await transaction(COIN, node, WALLET, command, {market, nonce, ...named, slippage: '100'});
  }

  const dir = mkdtempSync(join(tmpdir(), 'perpup-redeem-preview-'));
  t.after(() => rmSync(dir, {recursive: true, force: true}));
  const configFile = join(dir, 'site.json');
  writeFileSync(configFile, JSON.stringify(CONFIG));
  const printed = [];
  assert.equal(await run(['request-redeem', '--market', market, '--wallet', WALLET, '--shares', '1000', '--min', '1000',
    '--max-forfeit', '0', '--nonce', '8', '--config', configFile, '--rpc', 'https://node.invalid'],
  {connectionOf: () => rpc, print: value => printed.push(JSON.parse(value)), note: () => {}}), 0);
  const preview = printed[0].summary.at(-1).atCurrentMark;
  assert.equal(preview.sharesToKeep, '17');
  assert.equal(preview.bufferGivenUpUsdcBaseUnits, '17');

  fundPosition(accounts, selected, 0n);
  accounts.get(maker).data.writeBigUInt64LE(1_000n, 104);
  accounts.get(maker).data.writeBigUInt64LE(0n, 112);
  accounts.get(maker).data.writeBigUInt64LE(0n, 128);
  accounts.get(maker).data.writeBigUInt64LE(300n, 200);
  accounts.get(market).data.writeBigUInt64LE(0n, 392);
  const gainOnly = {...args, maxForfeit: 300n};
  const gainPreview = (await transaction(COIN, node, WALLET, 'request-redeem', gainOnly)).summary.at(-1).atCurrentMark;
  assert.equal(gainPreview.unpaidGainGivenUpUsdcBaseUnits, 300n);
  assert.equal(gainPreview.bufferGivenUpUsdcBaseUnits, 0n);
  assert.equal(gainPreview.sharesToKeep, 300n);
  // The pool's unpaid gain is more than the default slippage of what the shares are worth: the client says what it takes.
  const all = {market, nonce, shares: 1_000n};
  const need = gainPreview.paymentUsdcBaseUnits;
  const percent = (300n * 10_000n + need + 299n) / (need + 300n);
  await assert.rejects(transaction(COIN, node, WALLET, 'request-redeem', all),
    new RegExp(`needs slippage of ${percent / 100n}`));
  const slack = await transaction(COIN, node, WALLET, 'request-redeem', {...all, slippage: '100'});
  assert.deepEqual(slack.summary.at(-1).forAllRequestedShares, {leastUsdcBaseUnits: 0n, mostUnpaidGainGivenUpUsdcBaseUnits: need + 300n});
});

test('status offers immediate execution of an expired request', async () => {
  const {accounts, markets: [selected], node} = world({graduated: true});
  const {pool, market, price, userShares} = selected;
  const nonce = 8;
  const request = pda(SITE.wrapper, 'lprq', keyBytes(pool), keyBytes(WALLET), le(nonce, 4));
  accounts.set(request, record(SITE.wrapper, 208, 'PULPRQ02', [[16, pool], [48, WALLET], [80, ata(SITE.quoteMint)], [112, userShares]],
    [[12, nonce, 4], [144, 125n], [160, 90n]]));
  const row = async () => (await holdings(COIN, node, WALLET)).find(row => row.request === request);
  const simulate = node.simulate;
  node.simulate = (instructions, ...rest) => {
    assert.ok(!instructions.some(ix => ix.programId === SITE.wrapper && ix.data[0] === 21), 'an expired request needs no execution trial');
    return simulate(instructions, ...rest);
  };
  for (const slot of [1_590n, 3_518n]) {
    node.clock = async () => ({slot, now: 125n});
    const expired = await row();
    assert.deepEqual([expired.market, expired.send, expired.waits], [market, 'execute', null]);
    assert.match(expired.state, /anyone can return/);
  }
  accounts.delete(price);
  assert.equal((await row()).send, 'execute');
});

test('a refused pool refresh leaves status and the signed limits visible without quoting money', async () => {
  const {accounts, markets: [selected], node} = world({graduated: true});
  fundPosition(accounts, selected, 240n);
  const simulate = node.simulate;
  node.simulate = (instructions, wallet, addresses) => addresses.includes(selected.maker)
    ? {code: 107, accounts: []} : simulate(instructions, wallet, addresses);
  const site = {...COIN, terms: selected.terms, epoch: selected.epoch};
  const row = (await holdings(site, node, WALLET)).find(row => row.holding === 'pool shares');
  assert.deepEqual(row.liquidity, {unavailable: 'the refresh of the pool could not be simulated (107)'});
  const {summary} = await transaction(site, node, WALLET, 'request-redeem',
    {shares: 600n, minOut: 1_000n, maxForfeit: 27n, nonce: 8, flags: 2});
  assert.equal(summary.at(-1).forAllRequestedShares.leastUsdcBaseUnits, 1_000n);
  assert.deepEqual(summary.at(-1).atCurrentMark, row.liquidity);
});

test('deposit, execution, cancellation and collection wire messages bind the selected market and request', async () => {
  const {accounts, markets, node} = world({graduated: true});
  const nonce = 0x01020304;
  const quote = ata(SITE.quoteMint);
  const system = '11111111111111111111111111111111';
  accounts.set(quote, record(SOL_TOKEN_PROGRAM, 165, '', [[0, SITE.quoteMint], [32, WALLET]], [[108, 1, 1]]));
  for (const [i, market] of markets.entries()) {
    const {pool, shareMint, userShares, shareEscrow, price, maker, feeEscrow} = market;
    const request = pda(SITE.wrapper, 'lprq', keyBytes(pool), keyBytes(WALLET), le(nonce, 4));
    const depositEscrow = pda(SITE.wrapper, 'desc', keyBytes(pool));
    const reward = pda(SITE.wrapper, 'rwrd', keyBytes(pool));
    putKey(accounts.get(pool).data, 368, depositEscrow);
    const pending = record(SITE.wrapper, 208, 'PULPRQ02', [[16, pool], [48, WALLET], [80, quote], [112, userShares]],
      [[12, nonce, 4], [144, 123n], [152, 45n], [184, BigInt(i + 100)]]);
    accounts.set(request, pending);
    const args = {market: pool, nonce, amount: 123n, minOut: 45n, maxLoss: 7n};
    // The signed limit is the amount times the slippage, 3 percent unless named; below what the pool needs nothing is built.
    const unnamed = {...args, maxLoss: undefined};
    for (const [slippage, signed] of [[undefined, 3n], ['2', 2n], ['10', 12n]]) {
      const {instructions} = await transaction(COIN, node, WALLET, 'request-deposit', {...unnamed, slippage});
      assert.deepEqual(fromMessage(instructions, SITE.wrapper).data.subarray(29), le(signed, 8), slippage);
    }
    await assert.rejects(transaction(COIN, node, WALLET, 'request-deposit', {...unnamed, slippage: '1'}), /^Error: needs slippage of 1\.63%$/);
    for (const [command, opcode, keys, signers, writable] of [
      ['request-deposit', 12, [WALLET, pool, market.market, depositEscrow, request, quote, userShares, shareMint, SITE.quoteMint, SOL_TOKEN_PROGRAM, system],
        [0], [0, 1, 3, 4, 5]],
      ['execute', 21, [WALLET, pool, shareMint, market.market, maker, price, reward, feeEscrow, SITE.dex, SITE.vault, SITE.quoteMint,
        SOL_TOKEN_PROGRAM, SITE.core, request, WALLET, quote, userShares, depositEscrow, shareEscrow],
      [0, 14], [0, 1, 2, 3, 4, 7, 9, 13, 14, 15, 16, 17, 18]],
      ['cancel', 22, [WALLET, pool, market.market, price, request, WALLET, depositEscrow, quote, SITE.quoteMint, SOL_TOKEN_PROGRAM],
        [0, 5], [0, 1, 4, 5, 6, 7]],
      ['collect', 23, [WALLET, pool, request, depositEscrow, shareEscrow, quote, userShares, SITE.quoteMint, shareMint, SOL_TOKEN_PROGRAM],
        [0], [0, 1, 2, 3, 4, 5, 6]],
    ]) {
      if (command === 'collect') pending.data[11] = 3;
      const {instructions, summary} = await transaction(COIN, node, WALLET, command, args);
      const wire = fromMessage(instructions, SITE.wrapper);
      const fields = command === 'request-deposit' ? [le(123, 8), le(45, 8), le(nonce, 4), le(672_000, 8), le(7, 8)] : [];
      assert.deepEqual(wire.data, Buffer.concat([Buffer.of(opcode), ...fields]), command);
      assert.deepEqual(wire.accounts, keys.map(keyBytes), command);
      wireFlags(wire, signers, writable);
      const step = summary.at(-1);
      assert.deepEqual([step.coin, step.curve, step.pool, step.market, step.request], [SITE.mint, market.curve, pool, market.market, request], command);
      if (command === 'collect') assert.equal(step.usdcBaseUnits, BigInt(i + 100));
      if (command === 'request-deposit') {
        assert.deepEqual([step.maxLossUsdcBaseUnits, step.atCurrentMark.lossOnLeavingAtOnceUsdcBaseUnits], [7n, 2n]);
      }
    }
    const {summary} = await transaction(COIN, node, WALLET, 'settle-fees', args);
    assert.deepEqual([summary.at(-1).coin, summary.at(-1).curve, summary.at(-1).pool, summary.at(-1).market],
      [SITE.mint, market.curve, pool, market.market]);
  }
});

for (const graduated of [false, true]) {
  test(`one ${graduated ? 'graduated' : 'frozen'} curve of another release has one row and does not block the rest of the coin`, async () => {
    const {accounts, markets: [local, foreign], node} = world({graduated});
    const notes = [];
    node.note = message => notes.push(message);
    const wrapper = address(91);
    const core = address(92);
    const dex = address(93);
    const release = address(94);
    const newRelease = {owner: SITE.register, data: Buffer.from(accounts.get(RELEASE).data)};
    for (const [offset, key] of [[64, wrapper], [256, dex], [288, core]]) putKey(newRelease.data, offset, key);
    accounts.set(release, newRelease);
    const curve = accounts.get(foreign.curve).data;
    putKey(curve, 376, release);
    const pool = graduated ? pda(wrapper, 'curv', keyBytes(foreign.curve), le(foreign.epoch, 2)) : null;
    const market = graduated ? pda(wrapper, 'mrkt', keyBytes(pool), le(foreign.number, 8)) : null;
    if (graduated) {
      putKey(curve, 344, pool);
      putKey(curve, 504, market);
      const poolAccount = accounts.get(foreign.pool);
      const marketAccount = accounts.get(foreign.market);
      accounts.delete(foreign.pool);
      accounts.delete(foreign.market);
      poolAccount.owner = wrapper;
      putKey(poolAccount.data, 112, market);
      putKey(poolAccount.data, 432, release);
      marketAccount.owner = core;
      putKey(marketAccount.data, 16, dex);
      putKey(marketAccount.data, 144, pool);
      accounts.set(pool, poolAccount);
      accounts.set(market, marketAccount);
      accounts.get(PORTFOLIO).data.fill(0, 136 + 96, 136 + 192);
    } else {
      curve[8] = 1;
    }
    const shown = await marketsOf(COIN, node);
    assert.equal(shown.markets.length, 2);
    const [other] = shown.markets.filter(row => row.curve === foreign.curve);
    assert.deepEqual([other.curvePhase, other.marketState, other.release, other.wrapper, other.pool, other.market],
      [graduated ? 'graduated' : 'frozen', 'other release', release, wrapper, pool, market]);
    assert.equal(shown.totalCeilingUsdcBaseUnits, graduated ? 10_000_000n : 0n);
    const rows = await holdings(COIN, node, WALLET);
    const foreignRows = rows.filter(row => row.curve === foreign.curve);
    assert.equal(foreignRows.length, 1);
    assert.deepEqual([foreignRows[0].state, foreignRows[0].release, foreignRows[0].pool], ['other release', release, pool]);
    assert.ok(rows.some(row => row.curve === local.curve && row.holding === (graduated ? 'pool shares' : 'curve shares')));
    const named = await selectMarket(COIN, node, market ?? foreign.curve);
    const selectedRows = await holdings(named, node, WALLET);
    assert.deepEqual(selectedRows.filter(row => row.state === 'other release'), foreignRows);
    assert.ok(selectedRows.some(row => row.holding === 'free trading money' && row.amount === 7n && row.portfolio === PORTFOLIO));
    if (graduated) assert.ok(selectedRows.some(row => row.holding === 'position' && row.market === local.market && row.portfolio === PORTFOLIO));
    const {summary} = await transaction(COIN, node, WALLET, graduated ? 'redeem' : 'sell',
      {market: graduated ? local.pool : local.curve, shares: 3n, minOut: 1n, flags: 1});
    assert.equal(summary.at(-1).curve, local.curve);
    assert.deepEqual(notes, []);
  });
}

test('an overtaken epoch is identified in choices and the purchase preview, and still takes purchases', async () => {
  const {accounts, markets: [old, successor], node} = world({offers: [OFFERS[0], OFFERS[0]]});
  accounts.get(old.curve).data[11] = 1;
  const {markets} = await marketsOf(COIN, node);
  assert.equal(markets.find(row => row.curve === old.curve).curvePhase, 'overtaken');
  assert.equal(markets.find(row => row.curve === successor.curve).curvePhase, 'open');
  const args = {net: 11_000n, maxSpend: 18_000n, minShares: 25n};
  await assert.rejects(transaction(COIN, node, WALLET, 'buy', args), error => {
    assert.ok(error.message.split('\n').find(line => line.startsWith(old.curve)).includes('overtaken'));
    return true;
  });
  const {instructions, summary} = await transaction(COIN, node, WALLET, 'buy', {...args, market: old.curve});
  assert.equal(summary.at(-1).curvePhase, 'overtaken');
  assert.deepEqual(fromMessage(instructions, SITE.curve).accounts[1], keyBytes(old.curve));
});

test('--market starts at the named address and resolves its linked accounts without a listing', async () => {
  const {markets: [market], node} = world({graduated: true});
  node.list = () => assert.fail('an explicit market must not call getProgramAccounts');
  const load = node.load;
  const reads = [];
  node.load = addresses => { reads.push(addresses); return load(addresses); };
  for (const [named, linked] of [[market.curve, []], [market.pool, [[market.curve, RELEASE]]],
    [market.market, [[market.pool], [market.curve, RELEASE]]]]) {
    reads.length = 0;
    const site = await selectMarket(COIN, node, named);
    assert.deepEqual(reads, [[named], ...linked]);
    assert.deepEqual([site.terms, site.epoch], [market.terms, market.epoch]);
  }
  const {summary} = await transaction(COIN, node, WALLET, 'redeem', {market: market.pool, shares: 1n, minOut: 1n});
  assert.equal(summary.at(-1).pool, market.pool);
});

test('an explicitly named market of another coin identifies the address and both coins', async () => {
  const {markets: [market], node} = world({graduated: true});
  const otherCoin = address(98);
  const site = {...COIN, mint: otherCoin};
  node.list = () => assert.fail('an explicit market must not call getProgramAccounts');
  for (const [named, kind] of [[market.curve, 'curve'], [market.pool, 'pool'], [market.market, 'Core market']]) {
    await assert.rejects(selectMarket(site, node, named), {
      message: `--market ${named} is a ${kind} for coin ${SITE.mint}; the configuration is for ${otherCoin}`,
    });
  }
});

for (const kind of ['curve', 'pool']) {
  test(`a copied ${kind} record at the wrong address is rejected both directly and in the listing`, async () => {
    const {accounts, markets: [market], node} = world({graduated: true});
    const wrong = address(99);
    accounts.set(wrong, accounts.get(market[kind]));
    const error = kind === 'curve' ? /not the address of its terms/ : /invalid pool/;
    await assert.rejects(selectMarket(COIN, node, wrong), error);
    await assert.rejects(marketsOf(COIN, node), error);
  });
}

test('a pool and curve must agree even at their expected addresses', async () => {
  const {accounts, markets: [market], node} = world({graduated: true});
  putKey(accounts.get(market.pool).data, 80, address(99));
  await assert.rejects(selectMarket(COIN, node, market.pool), /records of curve .* and pool .* disagree/);
  await assert.rejects(marketsOf(COIN, node), /records of curve .* and pool .* disagree/);
});

test('market inventory joins both record types and sums the active ceiling notional', async () => {
  const {accounts, markets, node, rpc} = world({graduated: true});
  const result = await marketsOf(COIN, node);
  assert.equal(result.coin, SITE.mint);
  assert.equal(result.totalCeilingUsdcBaseUnits, 22_500_000n);
  assert.equal(result.markets.length, markets.length);
  for (const {curve, pool, market, terms, ceiling} of markets) {
    const row = result.markets.find(entry => entry.curve === curve);
    assert.deepEqual([row.pool, row.market, row.terms, row.ceilingContracts, row.marketState], [pool, market, terms, ceiling, 'active']);
    assert.equal(row.ceilingUsdcBaseUnits, ceiling * row.markPrice / 1_000_000n);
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

test('the inventory lists funding curves before pools exist', async () => {
  const {accounts, markets, node} = world();
  const result = await marketsOf(COIN, node);
  assert.equal(result.totalCeilingUsdcBaseUnits, 0n);
  assert.deepEqual(result.markets.map(row => [row.curve, row.curvePhase, row.pool]).sort(),
    markets.map(row => [row.curve, 'open', null]).sort());
});

test('status tells the ceiling of each side and what each side has open, per market', async () => {
  const {accounts, markets, node} = world({graduated: true});
  markets.forEach(({market}, i) => {
    accounts.get(market).data.writeBigUInt64LE(BigInt(7 + i), 320);
    accounts.get(market).data.writeBigUInt64LE(BigInt(3 + i), 328);
  });
  const rows = (await holdings(COIN, node, WALLET)).filter(row => row.holding === 'position');
  for (const [i, {market, ceiling}] of markets.entries()) {
    const row = rows.find(row => row.market === market);
    const mark = accounts.get(market).data.readBigUInt64LE(280);
    assert.deepEqual([row.ceilingContracts, row.ceilingUsdcBaseUnits, row.openLongContracts, row.openShortContracts],
      [ceiling, ceiling * mark / 1_000_000n, BigInt(7 + i), BigInt(3 + i)]);
  }
  for (const {curve} of markets) {
    const [row, listed] = [rows, (await marketsOf(COIN, node)).markets].map(all => all.find(row => row.curve === curve));
    assert.deepEqual([listed.ceilingUsdcBaseUnits, listed.openLongContracts, listed.openShortContracts],
      [row.ceilingUsdcBaseUnits, row.openLongContracts, row.openShortContracts]);
  }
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

test('a coin-only preview shows the flag to add and --send requires a named market before any RPC call', async t => {
  const {markets: [market], rpc} = world();
  const dir = mkdtempSync(join(tmpdir(), 'perpup-market-consent-'));
  t.after(() => rmSync(dir, {recursive: true, force: true}));
  const configFile = join(dir, 'site.json');
  writeFileSync(configFile, JSON.stringify({...CONFIG, terms: undefined, epoch: undefined}));
  const list = rpc.getProgramAccounts;
  rpc.getProgramAccounts = async (...args) => (await list(...args)).filter(({pubkey}) => pubkey === market.curve);
  const printed = [];
  const go = (...args) => run([...args, '--config', configFile, '--rpc', 'https://node.invalid'],
    {connectionOf: () => rpc, print: value => printed.push(JSON.parse(value)), note: () => {}});
  const buyArgs = ['buy', '--wallet', WALLET, '--net', '11000', '--max-spend', '18000', '--min-shares', '25'];
  await t.test('a preview prints the curve flag only when it was selected from the listing', async () => {
    assert.equal(await go(...buyArgs), 0);
    assert.equal(printed.pop().marketFlag, `--market ${market.curve}`);
    assert.equal(await go(...buyArgs, '--market', market.curve), 0);
    assert.equal(printed.pop().marketFlag, undefined);
  });
  await t.test('every market command requires consent to its market before any RPC call', async () => {
    for (const command of COMMANDS.filter(name => !['withdraw', 'refresh', 'liquidate'].includes(name))) {
      await assert.rejects(run([command, '--send', '--wallet', WALLET, '--config', configFile, '--rpc', 'https://node.invalid'],
        {connectionOf: () => assert.fail('an unnamed market must be refused before connecting')}), /--send requires --market or terms and epoch/);
    }
    await assert.rejects(go(...buyArgs, '--send', '--market', market.curve), /--send needs --keypair/);
    writeFileSync(configFile, JSON.stringify(CONFIG));
    await assert.rejects(go(...buyArgs, '--send'), /--send needs --keypair/);
  });
  assert.equal(rpc.calls.sent.length, 0);
});

test('a g0004 epoch requires terms while a released configuration can name an epoch alone', () => {
  const epochOnly = {...CONFIG, terms: undefined, epoch: 7};
  assert.throws(() => parseSite(JSON.stringify(epochOnly)), /configuration with "epoch" also needs "terms"/);
  assert.equal(parseSite(JSON.stringify({...epochOnly, layout: 'g0003'})).epoch, 7);
});

/** The order that a trade asks of the market at `place`: how many contracts and at what worst price. */
const orderOf = (data, place) => ({contracts: data.readBigUInt64LE(3 + place * 18), limit: data.readBigUInt64LE(11 + place * 18)});

test('a refusal that only the named price limit gives is said as that, with the limit unchanged', async () => {
  const {markets: [selected], node} = world({graduated: true});
  const simulate = node.simulate;
  const asked = [];
  node.simulate = (instructions, wallet, addresses) => {
    const trade = instructions.find(ix => ix.programId === SITE.core && ix.data[0] === 23);
    if (!trade) return simulate(instructions, wallet, addresses);
    asked.push(orderOf(trade.data, 0).limit);
    return orderOf(trade.data, 0).limit > 100n ? {code: 30, accounts: []} : simulate(instructions, wallet, addresses);
  };
  await assert.rejects(transaction(COIN, node, WALLET, 'close', {market: selected.market, portfolio: PORTFOLIO, limit: 101n}),
    /your price limit of 101 refuses this close/);
  assert.equal(asked[0], 101n);
});

test('a batch close names its markets, goes on with what is open and repeats a landed close only with --again', async t => {
  const {accounts, markets, rpc} = world({graduated: true});
  const signer = Keypair.generate();
  putKey(accounts.get(PORTFOLIO).data, 40, signer.publicKey);
  const open = Buffer.from(accounts.get(PORTFOLIO).data);
  const dir = mkdtempSync(join(tmpdir(), 'perpup-batch-'));
  t.after(() => rmSync(dir, {recursive: true, force: true}));
  const files = markets.map((market, i) => {
    const file = join(dir, `site${i}.json`);
    writeFileSync(file, JSON.stringify({...CONFIG, epoch: market.epoch,
      terms: JSON.parse(JSON.stringify(market.terms, (_, v) => (typeof v === 'bigint' ? v.toString() : v)))}));
    return file;
  });
  writeFileSync(join(dir, 'key.json'), JSON.stringify([...signer.secretKey]), {mode: 0o600});

  /** The places of the markets that the trade of a packet closes, and the portfolio behind it. */
  const closed = wire => {
    const trade = decodeMessage(wire.subarray(1 + 64 * wire[0])).find(ix => ix.program.equals(keyBytes(SITE.core)) && ix.data[0] === 23);
    const data = Buffer.from(accounts.get(PORTFOLIO).data);
    const places = [];
    for (let i = 0; i < (trade?.accounts.length ?? 7) - 7; i += 1) {
      if (orderOf(trade.data, i).contracts === 0n) continue;
      const at = markets.findIndex(market => keyBytes(market.market).equals(trade.accounts[7 + i]));
      data.fill(0, 136 + at * 96, 136 + (at + 1) * 96);
      places.push(at);
    }
    return {places, data};
  };
  rpc.simulate = async (wire, {addresses = []} = {}) => ({err: null, logs: [], unitsConsumed: 1,
    accounts: addresses.map(k => (k === PORTFOLIO ? closed(wire).data : accounts.get(k)?.data ?? null))});
  const sent = [];
  let fails = null;
  const outcomes = new Map();
  let landed = 0;
  rpc.sendRawTransaction = async wire => {
    const {places, data} = closed(wire);
    const failed = places.includes(fails);
    const signature = encodeBase58(wire.subarray(1, 65));
    outcomes.set(signature, {confirmationStatus: 'finalized', err: failed ? {InstructionError: [1, {Custom: 30}]} : null});
    if (!failed) accounts.get(PORTFOLIO).data = data;
    sent.push({places, signature});
    landed += 1;
  };
  const call = rpc.call;
  rpc.call = async (method, params) => (method === 'getSignatureStatuses'
    ? {context: {slot: 100}, value: [outcomes.get(params[0][0]) ?? null]} : call(method, params));
  const printed = [];
  const go = (...more) => run(['close-all', '--portfolio', PORTFOLIO, '--also', files[1], '--limits', '500,500', '--config', files[0],
    '--keypair', join(dir, 'key.json'), '--rpc', 'https://node.invalid', '--journal', join(dir, 'journal'), ...more],
  {connectionOf: () => rpc, print: value => printed.push(JSON.parse(value)), note: () => {}, pollMs: 0, polls: 3});

  // A journal that holds a batch close of the form without market names: a plain sentence, and nothing is sent.
  const identity = {genesis: await rpc.getGenesisHash(), signer: signer.publicKey, register: SITE.register};
  await withJournal(join(dir, 'older'), identity, journal => {
    for (const [signature, portfolio] of [['earlier', PORTFOLIO], ['elsewhere', address(99)]]) {
      journal.packet({command: 'close-all', args: {portfolio, limits: '500,500'}, summary: [], signature, wire: '', lastValidBlockHeight: 1});
      journal.status(signature, 'landed');
    }
  });
  await assert.rejects(go('--send', '--journal', join(dir, 'older')), /does not name its markets.*Nothing was sent.*--again earlier/s);
  assert.equal(sent.length, 0);
  assert.equal(await go('--send', '--journal', join(dir, 'older'), '--again', 'earlier'), 0);
  assert.deepEqual(sent.map(one => one.places), [[0], [1]]);
  sent.length = 0;
  accounts.get(PORTFOLIO).data = Buffer.from(open);
  printed.length = 0;

  assert.equal(await go(), 0);
  assert.deepEqual(printed.map(one => [one.packet, one.simulated, one.markets.map(row => [row.market, row.limit])]),
    markets.map((market, i) => [`${i + 1} of 2`, i === 0, [[market.market, '500']]]));
  assert.equal(sent.length, 0);

  fails = 1;
  assert.notEqual(await go('--send'), 0);
  assert.deepEqual(sent.map(one => one.places), [[0], [1]]);
  fails = null;
  printed.length = 0;
  assert.equal(await go('--send'), 0);
  assert.deepEqual(sent.map(one => one.places), [[0], [1], [1]]);
  assert.ok(printed.some(one => one.done?.[0]?.market === markets[0].market && one.done[0].signature === sent[0].signature));

  // Both positions are open again: the same line closes neither without --again.
  accounts.get(PORTFOLIO).data = Buffer.from(open);
  await assert.rejects(go('--send'), new RegExp(`--again ${sent[0].signature}`));
  assert.equal(sent.length, 3);
  assert.equal(await go('--send', '--again', sent[0].signature), 0);
  assert.deepEqual(sent.map(one => one.places), [[0], [1], [1], [0]]);
});

test('a redemption preview takes the pool and its market from the same simulation', async () => {
  const preview = async (markPrice, simulatedMark) => {
    const {accounts, markets: [selected], node} = world({graduated: true});
    fundPosition(accounts, selected, 240n);
    accounts.get(selected.market).data.writeBigUInt64LE(markPrice, 280);
    const simulate = node.simulate;
    node.simulate = (instructions, wallet, addresses) => {
      if (!addresses.includes(selected.maker)) return simulate(instructions, wallet, addresses);
      const moved = Buffer.from(accounts.get(selected.market).data);
      moved.writeBigUInt64LE(simulatedMark, 280);
      return {code: null, accounts: addresses.map(address => (address === selected.market ? moved : accounts.get(address).data))};
    };
    const site = {...COIN, terms: selected.terms, epoch: selected.epoch};
    const {summary} = await transaction(site, node, WALLET, 'request-redeem',
      {shares: 600n, minOut: 1n, maxForfeit: 1_000_000n, nonce: 8, flags: 2});
    return summary.at(-1).atCurrentMark;
  };
  const recorded = 2_500_000n;
  const later = 25_000_000n;
  assert.deepEqual(await preview(recorded, later), await preview(later, later));
  assert.notDeepEqual(await preview(recorded, later), await preview(recorded, recorded));
});

test('a holding shows the mark that its pool figures were computed with', async () => {
  const {accounts, markets: [selected], node} = world({graduated: true});
  fundPosition(accounts, selected, 240n);
  const simulate = node.simulate;
  node.simulate = (instructions, wallet, addresses) => {
    if (!addresses.includes(selected.maker)) return simulate(instructions, wallet, addresses);
    const moved = Buffer.from(accounts.get(selected.market).data);
    moved.writeBigUInt64LE(25_000_000n, 280);
    return {code: null, accounts: addresses.map(address => (address === selected.market ? moved : accounts.get(address).data))};
  };
  const row = (await holdings(COIN, node, WALLET)).find(found => found.holding === 'pool shares' && found.market === selected.market);
  assert.equal(row.liquidity.markPrice, 25_000_000n);
});

test('a price limit is named as the reason also where the whole packet with its price steps is too large', async () => {
  const told = [];
  for (let extra = 0; extra <= 6; extra += 1) {
    const {accounts, markets: [selected, other], node} = world({graduated: true});
    const {data} = accounts.get(PORTFOLIO);
    for (let i = 0; i < extra; i += 1) {
      const key = address(120 + i);
      const market = Buffer.from(accounts.get(other.market).data);
      market.writeBigUInt64LE(BigInt(10 + i), 8);
      accounts.set(key, {owner: SITE.core, data: market});
      const leg = 136 + (2 + i) * 96;
      data[leg] = 1;
      data[leg + 1] = 1;
      data.writeBigUInt64LE(BigInt(10 + i), leg + 8);
      putKey(data, leg + 16, key);
      data.writeBigUInt64LE(100n, leg + 48);
    }
    // Every market of the portfolio gets the three price steps of a Pyth record.
    const keys = [selected.market, other.market, ...Array.from({length: extra}, (_, i) => address(120 + i))];
    for (const [i, key] of keys.entries()) {
      const adapter = address(130 + i);
      const price = address(140 + i);
      putKey(accounts.get(key).data, 48, oracleAuthorityAddress(SITE.adapterProgram, adapter));
      accounts.set(adapter, record(SITE.adapterProgram, 464, 0x5044414f, [[40, key], [72, price]]));
      accounts.set(price, record(PRICE_PROGRAM, 304, 'PUPRICE1', [[136, address(150 + i)]], [[8, 2, 1]]));
    }
    node.clock = async () => ({slot: 1_000n, now: 0n});
    const simulate = node.simulate;
    let steps = 0;
    node.simulate = (instructions, wallet, addresses) => {
      const trade = instructions.find(ix => ix.programId === SITE.core && ix.data[0] === 23);
      if (!trade) return instructions.some(ix => ix.programId === PRICE_PROGRAM) && !addresses.length
        ? (steps += 1, {code: null, accounts: []}) : simulate(instructions, wallet, addresses);
      if (orderOf(trade.data, 0).limit > 100n) return {code: 30, accounts: []};
      return simulate(instructions, wallet, addresses);
    };
    told.push(await transaction(COIN, node, WALLET, 'close', {market: selected.market, portfolio: PORTFOLIO, limit: 101n})
      .then(() => 'built', error => error.message));
    assert.ok(steps > 0);
  }
  for (const message of told) assert.match(message, /your price limit of 101 refuses this close/);
});

test('the dry run of a redemption also tells what is free now', async () => {
  const {accounts, markets: [selected], node} = world({graduated: true});
  fundPosition(accounts, selected, 240n, 1_000n);
  const site = {...COIN, terms: selected.terms, epoch: selected.epoch};
  const row = (await holdings(site, node, WALLET)).find(row => row.holding === 'pool shares');
  const {summary} = await transaction(site, node, WALLET, 'request-redeem', {shares: 600n, minOut: 1n, maxForfeit: 1_000_000n, nonce: 8, flags: 2});
  assert.equal(summary.at(-1).atCurrentMark.freeNowUsdcBaseUnits, row.liquidity.freeUsdcBaseUnits);
  assert.ok(row.liquidity.freeUsdcBaseUnits > 0n);
});

/** A node whose pool is shown another unpaid gain by every reading, the first one the smallest, and the readings it gave. */
function moving(accounts, node, selected, gains) {
  const simulate = node.simulate;
  let reads = 0;
  node.simulate = async (instructions, wallet, addresses) => {
    if (!addresses.includes(selected.maker)) return simulate(instructions, wallet, addresses);
    const pool = Buffer.from(accounts.get(selected.maker).data);
    pool.writeBigUInt64LE(gains[Math.min(reads, gains.length - 1)], 104);
    const price = Buffer.from(accounts.get(selected.price).data);
    price.writeBigUInt64LE(BigInt(700 + reads) << 16n, 224);
    reads += 1;
    return {code: null, accounts: addresses.map(key => (key === selected.maker ? pool : key === selected.price ? price : accounts.get(key).data))};
  };
  return () => reads;
}

test('the limits that a request signs and the figures shown beside them are those of one reading of the pool', async () => {
  for (const slippage of [undefined, '3']) {
    for (const [command, named] of [['request-redeem', {shares: 100n}], ['request-deposit', {amount: 1_000_000n}]]) {
      const {accounts, markets: [selected], node} = world({graduated: true});
      fundPosition(accounts, selected, 200n, 1_000n);
      const reads = moving(accounts, node, selected, [90_000_000n, 100_000_000n]);
      const {summary, snapshot} = await transaction(COIN, node, WALLET, command, {market: selected.market, nonce: 8, slippage, ...named});
      const shown = summary.at(-1);
      assert.equal(reads(), 1, `${command} reads the pool once`);
      assert.deepEqual(shown.pricedAt, {slot: 700n, markPrice: 2_500_000n, lookPrice: 2_500_000n});
      assert.deepEqual(snapshot.pricedAt, shown.pricedAt);
      if (command === 'request-redeem') {
        const {leastUsdcBaseUnits: least, mostUnpaidGainGivenUpUsdcBaseUnits: most} = shown.forAllRequestedShares;
        const paid = shown.atCurrentMark.paymentUsdcBaseUnits;
        assert.equal(least, (paid * (slippage ? 97n : 99n) + 99n) / 100n);
        assert.deepEqual(snapshot.limits, {minOut: least, maxForfeit: most});
      } else {
        assert.ok(shown.atCurrentMark.lossOnLeavingAtOnceUsdcBaseUnits <= shown.maxLossUsdcBaseUnits);
        const {sharesMinted} = shown.atCurrentMark;
        assert.ok(sharesMinted > 0n);
        assert.equal(shown.leastShares, (sharesMinted * 97n + 99n) / 100n, 'never without a least number of shares');
        assert.deepEqual(snapshot.limits, {minOut: shown.leastShares, maxLoss: shown.maxLossUsdcBaseUnits});
      }
      assert.ok(snapshot.values.equity > 0n && Object.isFrozen(snapshot));
    }
  }
});

test('status reads the pool once for its shares and its requests', async () => {
  const {accounts, markets: [selected], node} = world({graduated: true});
  fundPosition(accounts, selected, 200n, 1_000n);
  const reads = moving(accounts, node, selected, [90_000_000n, 100_000_000n]);
  for (const nonce of [8, 9]) {
    accounts.set(pda(SITE.wrapper, 'lprq', keyBytes(selected.pool), keyBytes(WALLET), le(nonce, 4)),
      record(SITE.wrapper, 208, 'PULPRQ02', [[16, selected.pool], [48, WALLET], [80, ata(SITE.quoteMint)], [112, selected.userShares]],
        [[9, 1, 1], [12, nonce, 4], [144, 100n]]));
  }
  const {data} = accounts.get(selected.price);
  for (const [at, value] of [[93, 100n], [125, 100n], [208, 100n]]) data.writeBigUInt64LE(value, at);
  node.clock = async () => ({slot: 100n, now: 100n});
  const site = {...COIN, terms: selected.terms, epoch: selected.epoch};
  const rows = await holdings(site, node, WALLET);
  assert.equal(rows.filter(row => row.send === 'execute').length, 2);
  assert.equal(reads(), 1);
});

test('a look that is only stored prices no shares of a pool with a position', async () => {
  const {accounts, markets: [selected], node} = world({graduated: true});
  fundPosition(accounts, selected, 200n, 1_000n);
  accounts.get(selected.price).data.writeBigUInt64LE(99n << 16n, 224);
  const simulate = node.simulate;
  let looks = false;
  node.simulate = async (instructions, wallet, addresses) => (!looks && instructions.some(ix => ix.programId === PRICE_PROGRAM)
    ? {code: 1, accounts: []} : simulate(instructions, wallet, addresses));
  const reason = /cannot be looked at now.*only at a look of the same slot: ask again/;
  const args = {market: selected.market, nonce: 8, shares: 100n};
  await assert.rejects(transaction(COIN, node, WALLET, 'request-redeem', args), reason);
  // With named limits the request stands on its own, and no figure is told beside it.
  const named = (await transaction(COIN, node, WALLET, 'request-redeem', {...args, minOut: 1n, maxForfeit: 1n})).summary.at(-1);
  assert.match(named.atCurrentMark.unavailable, reason);
  assert.equal(named.pricedAt, undefined);
  const asks = {market: selected.market, nonce: 8, amount: 1_000n};
  await assert.rejects(transaction(COIN, node, WALLET, 'request-deposit', asks), /name the least number of shares you take \(--min\).*cannot be looked at now/);
  const deposit = (await transaction(COIN, node, WALLET, 'request-deposit', {...asks, minOut: 1n})).summary.at(-1);
  assert.match(deposit.atCurrentMark.unavailable, reason);
  const site = {...COIN, terms: selected.terms, epoch: selected.epoch};
  const liquidity = async () => (await holdings(site, node, WALLET)).find(row => row.holding === 'pool shares').liquidity;
  assert.match((await liquidity()).unavailable, reason);
  // The record of a Pyth price has no looks and needs none.
  accounts.get(selected.price).data[8] = 2;
  assert.ok((await liquidity()).poolEquityUsdcBaseUnits > 0n);
  accounts.get(selected.price).data[8] = 0;
  looks = true;
  assert.ok((await liquidity()).poolEquityUsdcBaseUnits > 0n);
});

test('an execution never outgrows the packet by the token accounts that its owner does not have', async () => {
  const wireBytes = instructions => compileLegacy([computeLimit(UNITS), priorityFee(1_000_000n), ...instructions], WALLET, address(99)).message.length + 65;
  for (const hop of [false, true]) {
    for (const missing of [0, 1, 2]) {
      const {accounts, markets: [selected], node} = world({graduated: true});
      fundPosition(accounts, selected, 200n, 1_000n);
      lookable(accounts, selected, hop);
      const quote = ata(SITE.quoteMint), nonce = 8;
      accounts.set(quote, record(SOL_TOKEN_PROGRAM, 165, '', [[0, SITE.quoteMint], [32, WALLET]], [[108, 1, 1]]));
      accounts.set(pda(SITE.wrapper, 'lprq', keyBytes(selected.pool), keyBytes(WALLET), le(nonce, 4)),
        record(SITE.wrapper, 208, 'PULPRQ02', [[16, selected.pool], [48, WALLET], [80, quote], [112, selected.userShares]],
          [[9, 1, 1], [10, 2, 1], [12, nonce, 4], [144, 100n]]));
      const gone = [quote, selected.userShares].slice(0, missing).map(key => [key, accounts.get(key)]);
      for (const [key] of gone) accounts.delete(key);
      const send = () => transaction(COIN, node, WALLET, 'execute', {market: selected.market, nonce});
      const executes = ({instructions}) => instructions.some(ix => ix.programId === SITE.wrapper && ix.data[0] === 21);
      const creates = ({instructions}) => instructions.filter(ix => ix.programId === ASSOCIATED_TOKEN_PROGRAM).length;
      const label = `${hop ? 'two pools' : 'one pool'}, ${missing} missing`;
      const first = await send();
      console.log(`[measure] ${label}: ${wireBytes(first.instructions)} bytes${first.accountsFirst ? ', the accounts alone' : ''}`);
      assert.ok(wireBytes(first.instructions) <= 1_232, label);
      assert.equal(creates(first), missing, label);
      assert.equal(first.funding.length, missing, `${label}: the rent is told`);
      assert.equal(executes(first), !first.accountsFirst, label);
      if (first.accountsFirst) assert.match(first.accountsFirst, /only creates your token accounts.*send `execute` again/);
      for (const [key, account] of gone) accounts.set(key, account);
      const then = await send();
      assert.deepEqual([executes(then), creates(then), then.accountsFirst], [true, 0, undefined], label);
      assert.ok(wireBytes(then.instructions) <= 1_232, label);
    }
  }
});

test('both requests create the accounts that their execution pays into, within the packet', async () => {
  for (const [command, named] of [['request-redeem', {shares: 100n, minOut: 1n, maxForfeit: 1n}], ['request-deposit', {amount: 1_000n, maxLoss: 30n}]]) {
    const {accounts, markets: [selected], node} = world({graduated: true});
    accounts.delete(selected.userShares);
    const {instructions, accountsFirst} = await transaction(COIN, node, WALLET, command, {market: selected.market, nonce: 8, ...named});
    const created = instructions.filter(ix => ix.programId === ASSOCIATED_TOKEN_PROGRAM).map(ix => ix.keys[1].pubkey);
    assert.deepEqual([created, accountsFirst], [[ata(SITE.quoteMint), selected.userShares], undefined], command);
    const bytes = compileLegacy([computeLimit(UNITS), priorityFee(1_000_000n), ...instructions], WALLET, address(99)).message.length + 65;
    assert.ok(bytes <= 1_232, `${command}: ${bytes}`);
  }
});

// Wallets close emptied token accounts for their rent, and anyone can send SOL to the address of one that is gone.
test('a token account that is closed, or an address that only holds SOL, is created again by the command that pays into it', async () => {
  for (const left of [null, {owner: '11111111111111111111111111111111', data: Buffer.alloc(0), lamports: 1_000_000}]) {
    const {accounts, markets: [selected], node} = world({graduated: true});
    const nonce = 7;
    const request = pda(SITE.wrapper, 'lprq', keyBytes(selected.pool), keyBytes(WALLET), le(nonce, 4));
    const depositEscrow = pda(SITE.wrapper, 'desc', keyBytes(selected.pool));
    putKey(accounts.get(selected.pool).data, 368, depositEscrow);
    const pending = record(SITE.wrapper, 208, 'PULPRQ02', [[16, selected.pool], [48, WALLET], [80, ata(SITE.quoteMint)], [112, selected.userShares]],
      [[11, 3, 1], [12, nonce, 4], [144, 123n], [152, 45n], [184, 100n], [192, 100n]]);
    accounts.set(request, pending);
    for (const address of [ata(SITE.quoteMint), selected.userShares]) {
      if (left) accounts.set(address, left);
      else accounts.delete(address);
    }
    const connection = {getMultipleAccounts: async asked => ({context: {slot: 1}, value: asked.map(address => accounts.get(address) ?? null)})};
    const {load} = nodeOf(connection, {note: () => {}});
    const creates = async command => (await transaction(COIN, {...node, load}, WALLET, command, {market: selected.market, nonce}))
      .instructions.filter(ix => ix.programId === ASSOCIATED_TOKEN_PROGRAM).map(ix => ix.keys[1].pubkey);
    assert.deepEqual(await creates('collect'), [ata(SITE.quoteMint), selected.userShares]);
    // A waiting redemption: cancelled, its shares come back; executed, it pays both.
    pending.data[11] = 0;
    pending.data[9] = 1;
    assert.deepEqual(await creates('cancel'), [selected.userShares]);
    assert.deepEqual(await creates('execute'), [ata(SITE.quoteMint), selected.userShares]);
  }
});

test('who executes the request of somebody else creates and pays no token account', async () => {
  const {accounts, markets: [selected], node} = world({graduated: true});
  const {pool, shareMint, market, maker, price, feeEscrow, shareEscrow} = selected;
  const other = address(41 + 160);
  const execution = lp.executeRequest({wrapper: SITE.wrapper, pool, shareMint, market, portfolio: maker, price, rewardRecipient: address(5), feeEscrow,
    dex: SITE.dex, vault: SITE.vault, quoteMint: SITE.quoteMint, tokenProgram: SITE.tokenProgram, core: SITE.core, depositEscrow: address(6), shareEscrow},
  {payer: other, request: address(7), record: {user: WALLET, quoteAccount: ata(SITE.quoteMint), shareAccount: selected.userShares}});
  accounts.delete(selected.userShares);
  const mints = [SITE.quoteMint, shareMint];
  assert.deepEqual(await missingAccounts(node, other, mints, [execution]), []);
  assert.equal((await missingAccounts(node, WALLET, mints, [execution])).length, 2);
});

test('token accounts that do not fit beside a command go ahead of it alone', async () => {
  const seen = new Set();
  for (let extra = 0; extra <= 6; extra += 1) {
    const {accounts, markets: [selected, other], node} = world({graduated: true});
    // The price steps of two markets take the room.
    for (const market of [selected, other]) lookable(accounts, market, market === selected);
    node.clock = async () => ({slot: 1_000n, now: 0n});
    const {data} = accounts.get(PORTFOLIO);
    for (let i = 0; i < extra; i += 1) {
      const key = address(200 + i), leg = 136 + (2 + i) * 96;
      const market = Buffer.from(accounts.get(other.market).data);
      market.writeBigUInt64LE(BigInt(10 + i), 8);
      accounts.set(key, {owner: SITE.core, data: market});
      data[leg] = data[leg + 1] = 1;
      data.writeBigUInt64LE(BigInt(10 + i), leg + 8);
      putKey(data, leg + 16, key);
      data.writeBigUInt64LE(100n, leg + 48);
    }
    accounts.delete(ata(SITE.quoteMint));
    const {instructions, accountsFirst} = await transaction(COIN, node, WALLET, 'withdraw', {portfolio: PORTFOLIO, amount: 1n});
    assert.ok(compileLegacy([computeLimit(UNITS), priorityFee(1n), ...instructions], WALLET, address(99)).message.length + 65 <= 1_232);
    seen.add(Boolean(accountsFirst));
    if (accountsFirst) {
      assert.match(accountsFirst, /only creates your token accounts.*send `withdraw` again/);
      assert.deepEqual(instructions.map(ix => ix.programId), [ASSOCIATED_TOKEN_PROGRAM]);
    }
  }
  assert.deepEqual([...seen].sort(), [false, true]);
});

/** What a node answers whose market takes the price of its source only in a transaction of its own: `takes` says for the
    programs and operations of a transaction whether it passes, as a refused code or null. */
const answering = (node, codeOf) => {
  const simulate = node.simulate;
  node.simulate = async (instructions, wallet, addresses) => {
    const has = (program, op) => instructions.some(ix => ix.programId === program && (op === undefined || ix.data[0] === op));
    const code = has(SITE.wrapper, 21) ? codeOf({record: has(SITE.adapterProgram), look: has(PRICE_PROGRAM)}) : null;
    return code === null ? simulate(instructions, wallet, addresses) : {code, accounts: []};
  };
};
const pendingRequest = (accounts, selected, wallet = WALLET) => accounts.set(pda(SITE.wrapper, 'lprq', keyBytes(selected.pool), keyBytes(wallet), le(8, 4)),
  record(SITE.wrapper, 208, 'PULPRQ02', [[16, selected.pool], [48, wallet], [80, ata(SITE.quoteMint)], [112, selected.userShares]],
    [[9, 1, 1], [10, 2, 1], [12, 8, 4], [144, 100n]]));
const kinds = instructions => instructions.map(ix => (ix.programId === PRICE_PROGRAM ? 'look' : ix.programId === SITE.adapterProgram ? 'record'
  : ix.programId === SITE.wrapper ? ({21: 'execution', 25: 'crank'})[ix.data[0]] ?? 'other' : 'other'));

test('the price goes alone before an execution, so that a refusal cannot take it back', async () => {
  const built = async (codeOf, args = {}) => {
    const {accounts, markets: [selected], node} = world({graduated: true});
    fundPosition(accounts, selected, 200n, 1_000n);
    pendingRequest(accounts, selected);
    answering(node, codeOf);
    accounts.set(ata(SITE.quoteMint), record(SOL_TOKEN_PROGRAM, 165, '', [[0, SITE.quoteMint], [32, WALLET]], [[108, 1, 1]]));
    const {instructions, pricesFirst, summary} = await transaction(COIN, node, WALLET, 'execute', {market: selected.market, nonce: 8, ...args});
    return {steps: kinds(instructions), pricesFirst, does: summary.at(-1).does};
  };
  // The market is at its price: a look and the execution, and no step that a refusal would roll back.
  const ready = await built(() => null);
  assert.deepEqual([ready.steps, ready.pricesFirst], [['look', 'execution'], undefined]);
  // It has to take the price first, whether one more step is enough for that or not.
  for (const enough of [true, false]) {
    const codeOf = ({record}) => (record && enough ? null : 1418);
    const first = await built(codeOf);
    assert.ok(!first.steps.includes('execution') && first.steps.includes('record'), `${enough}: ${first.steps}`);
    assert.match(first.pricesFirst, /only brings the market to the newest price.*send `execute` again/);
  }
  // Another refusal is not helped by a price.
  await assert.rejects(built(() => 1432), /the node refuses this now \(1432\)/);
});

/** The command line on a market whose price has to be brought `needed` times before an execution passes; `onSent` sees each transaction. */
function commandLine(t, {needed = 0, nonces = [8], onSent = () => {}, codeOf = () => null} = {}) {
  const {accounts, markets: [selected], rpc} = world({graduated: true});
  const signer = Keypair.generate();
  const owned = mint => findProgramAddress([signer.publicKey, SOL_TOKEN_PROGRAM, mint].map(keyBytes), ASSOCIATED_TOKEN_PROGRAM).address;
  for (const mint of [SITE.quoteMint, selected.shareMint]) accounts.set(owned(mint), record(SOL_TOKEN_PROGRAM, 165, '', [[0, mint], [32, signer.publicKey]], [[108, 1, 1]]));
  fundPosition(accounts, selected, 200n, 1_000n);
  const at = nonce => pda(SITE.wrapper, 'lprq', keyBytes(selected.pool), keyBytes(signer.publicKey), le(nonce, 4));
  const request = (nonce, slot = 0n) => accounts.set(at(nonce), record(SITE.wrapper, 208, 'PULPRQ02', [[16, selected.pool], [48, signer.publicKey],
    [80, owned(SITE.quoteMint)], [112, owned(selected.shareMint)]], [[9, 1, 1], [10, 2, 1], [12, nonce, 4], [144, 100n], [160, slot]]));
  nonces.forEach(nonce => request(nonce));
  const dir = mkdtempSync(join(tmpdir(), 'perpup-prices-'));
  t.after(() => rmSync(dir, {recursive: true, force: true}));
  writeFileSync(join(dir, 'site.json'), JSON.stringify(CONFIG));
  writeFileSync(join(dir, 'key.json'), JSON.stringify([...signer.secretKey]), {mode: 0o600});
  const outcomes = new Map();
  const line = {accounts, selected, at, request, sent: [], printed: [], notes: [], needed};
  const ops = wire => decodeMessage(wire.subarray(65)).map(ix => [encodeBase58(ix.program), ix.data[0]].join());
  const executes = wire => ops(wire).includes(`${SITE.wrapper},21`);
  rpc.sendRawTransaction = async wire => {
    const steps = ops(wire);
    line.sent.push(executes(wire) ? 'execute' : 'price');
    assert.ok(!executes(wire) || !steps.some(step => step.startsWith(SITE.adapterProgram) || step === `${SITE.wrapper},25`), 'the price and the execution apart');
    if (!executes(wire)) line.needed -= 1;
    outcomes.set(encodeBase58(wire.subarray(1, 65)), {confirmationStatus: 'finalized', err: null});
    onSent(line);
  };
  const call = rpc.call;
  rpc.call = async (method, params) => (method === 'getSignatureStatuses' ? {context: {slot: 100}, value: [outcomes.get(params[0][0]) ?? null]} : call(method, params));
  const simulate = rpc.simulate;
  rpc.simulate = async (wire, options) => {
    const code = codeOf(ops(wire)) ?? (line.needed > 0 && executes(wire) && !ops(wire).some(op => op.startsWith(SITE.adapterProgram)) ? 1418 : null);
    return code === null ? simulate(wire, options) : refusedWith(code, options);
  };
  line.rpc = rpc;
  line.go = (command, ...more) => run([command, '--market', selected.market, '--config', join(dir, 'site.json'), '--keypair', join(dir, 'key.json'),
    '--rpc', 'https://node.invalid', '--journal', join(dir, `journal-${line.needed}`), ...more],
  {connectionOf: () => rpc, print: value => line.printed.push(JSON.parse(value)), note: value => line.notes.push(value), pollMs: 0, polls: 3});
  return line;
}
const refusedWith = (code, {addresses = []} = {}) => ({err: {InstructionError: [1, {Custom: code}]}, logs: [], unitsConsumed: 1, accounts: addresses.map(() => null)});

test('one execute command brings the price alone, as often as it takes, and then executes', async t => {
  const line = commandLine(t, {needed: 2});
  assert.equal(await line.go('execute'), 0);
  assert.match(line.printed[0].pricesFirst, /executes nothing/);
  assert.deepEqual(line.sent, []);
  assert.equal(await line.go('execute', '--send'), 0);
  assert.deepEqual(line.sent, ['price', 'price', 'execute']);
  // A price that keeps running ahead ends the command at its limit, which the help names, and says what to do.
  [line.sent, line.needed] = [[], 1_000];
  assert.equal(await line.go('execute', '--send'), 1);
  assert.deepEqual(line.sent, Array(8).fill('price'));
  assert.match(line.notes.at(-1), /send `execute` again/);
  await assert.rejects(run([]), /at most 8 transactions in all/);
});

test('an execution stays with the request that it began with, and stops when that is gone', async t => {
  // Another request is the only one after the first price; or a new one has the same number.
  const swaps = {'another number': line => { line.accounts.delete(line.at(8)); line.request(9); }, 'the same number again': line => line.request(8, 77n),
    'none': line => line.accounts.delete(line.at(8))};
  for (const [what, onSent] of Object.entries(swaps)) {
    for (const named of [[], ['--nonce', '8']]) {
      const line = commandLine(t, {needed: 1, onSent});
      await assert.rejects(line.go('execute', '--send', ...named), /request 8, which this command began with, is gone.*acts on no other request/, what);
      assert.deepEqual(line.sent, ['price'], what);
    }
  }
  // A second open request does not stop the first one's execution, although the command names no number.
  const line = commandLine(t, {needed: 1, onSent: one => one.request(9)});
  assert.equal(await line.go('execute', '--send'), 0);
  assert.deepEqual(line.sent, ['price', 'execute']);
  assert.equal(line.printed.findLast(one => one.summary).summary.at(-1).nonce, 8);
});

test('a command that reads twice acts on the request that it chose first', async () => {
  for (const [command, state] of [['execute', 0], ['cancel', 0], ['collect', 3]]) {
    const {accounts, markets: [selected], node} = world({graduated: true});
    accounts.set(ata(SITE.quoteMint), record(SOL_TOKEN_PROGRAM, 165, '', [[0, SITE.quoteMint], [32, WALLET]], [[108, 1, 1]]));
    const at = nonce => pda(SITE.wrapper, 'lprq', keyBytes(selected.pool), keyBytes(WALLET), le(nonce, 4));
    const request = nonce => accounts.set(at(nonce), record(SITE.wrapper, 208, 'PULPRQ02', [[16, selected.pool], [48, WALLET], [80, ata(SITE.quoteMint)],
      [112, selected.userShares]], [[9, 1, 1], [10, 2, 1], [11, state, 1], [12, nonce, 4], [144, 100n]]));
    request(8);
    const load = node.load;
    let chosen = false, failed = false;
    // The answer behind the choice does not fit; by then only another request is open.
    node.load = async keys => {
      if (chosen && !failed) {
        failed = true;
        accounts.delete(at(8));
        request(9);
        throw new Incomplete('the node gave half an answer');
      }
      chosen ||= keys.includes(at(8));
      return load(keys);
    };
    await assert.rejects(transaction(COIN, node, WALLET, command, {market: selected.market}), /request 8, which this command began with, is gone/, command);
    assert.ok(failed, command);
  }
});

test('where the pool cannot be looked at, an execution sends nothing and says why', async t => {
  // The source's own step is refused; the execution misses the look, or first the newest price.
  for (const refused of [1474, 1418]) {
    const codeOf = ops => (ops.includes(`${PRICE_PROGRAM},2`) ? 1 : ops.includes(`${SITE.wrapper},21`) ? refused : null);
    const line = commandLine(t, {codeOf});
    await assert.rejects(line.go('execute', '--send'), /cannot be looked at now.*1474.*nothing is sent/);
    assert.deepEqual(line.sent, []);
  }
  // A look without a price is not helped by the record and the crank either.
  const line = commandLine(t, {codeOf: ops => (ops.includes(`${SITE.wrapper},21`) ? 1474 : null)});
  await assert.rejects(line.go('execute', '--send'), /shows no price.*nothing is sent/);
  assert.deepEqual(line.sent, []);
});

test('status does not name an execution that has no look', async () => {
  for (const [look, send, reason] of [[false, null, /cannot be looked at now/], [true, 'execute', /`execute` brings it there first/]]) {
    const {accounts, markets: [selected], node} = world({graduated: true});
    fundPosition(accounts, selected, 200n, 1_000n);
    pendingRequest(accounts, selected);
    const {data} = accounts.get(selected.price);
    for (const [at, value] of [[93, 100n], [125, 100n], [208, 100n]]) data.writeBigUInt64LE(value, at);
    node.clock = async () => ({slot: 100n, now: 100n});
    answering(node, ({record}) => (look ? (record ? null : 1418) : 1474));
    if (!look) {
      const simulate = node.simulate;
      node.simulate = async (instructions, ...rest) => (instructions.some(ix => ix.programId === PRICE_PROGRAM) ? {code: 1, accounts: []} : simulate(instructions, ...rest));
    }
    const site = {...COIN, terms: selected.terms, epoch: selected.epoch};
    const row = (await holdings(site, node, WALLET)).find(found => found.holding === 'redemption request');
    assert.equal(row.send, send);
    assert.match(row.waits.reason, reason);
  }
});

/**
 * A node on which the accounts of `large` take the place of the present ones from its `from`th answer on. Figures out of
 * one answer are those of one of the two states, whenever that is.
 */
function moves(node, large, from) {
  let answers = 0;
  const {load, simulate} = node;
  node.load = async keys => {
    const late = answers++ >= from;
    return (await load(keys)).map((found, i) => (late && large.has(keys[i]) ? large.get(keys[i]) : found));
  };
  node.simulate = async (instructions, wallet, addresses = []) => {
    const answer = await simulate(instructions, wallet, addresses);
    if (!addresses.length) return answer;
    const late = answers++ >= from;
    return {...answer, accounts: answer.accounts.map((data, i) => (late && large.has(addresses[i]) ? large.get(addresses[i]).data : data))};
  };
}
/** An account with the numbers at `offsets` doubled. */
const doubled = (accounts, key, offsets) => {
  const {owner, data} = accounts.get(key), then = Buffer.from(data);
  for (const at of offsets) then.writeBigUInt64LE(2n * data.readBigUInt64LE(at), at);
  return [key, {owner, data: then}];
};
/** More answers than any command here reads. */
const ANSWERS = 24;

test('every figure of a pool is computed from one answer of the node', async () => {
  for (const positioned of [true, false]) {
    const shown = new Set();
    for (let from = 0; from <= ANSWERS; from += 1) {
      const {accounts, markets: [selected], node} = world({graduated: true, supply: 1_000_000n});
      if (positioned) fundPosition(accounts, selected, 200n, 1_000n);
      else accounts.get(selected.maker).data.writeBigUInt64LE(10_000_000n, 104);
      // Everything doubles, the shares as well: a deposit buys the same in both states.
      moves(node, new Map([doubled(accounts, selected.maker, [104, 112, 128, 184]), doubled(accounts, selected.market, [320, 328, 336, 344, 392]),
        doubled(accounts, selected.shareMint, [36])]), from);
      const {summary} = await transaction({...COIN, terms: selected.terms, epoch: selected.epoch}, node, WALLET, 'request-deposit',
        {nonce: 8, amount: 1_000_000n, slippage: '50'});
      const {atCurrentMark: {sharesMinted}, leastShares, pricedAt} = summary.at(-1);
      assert.equal(leastShares, (sharesMinted + 1n) / 2n);
      assert.equal(pricedAt.markPrice, 2_500_000n);
      shown.add(sharesMinted);
    }
    const sorted = [...shown].sort((a, b) => (a < b ? -1 : 1));
    assert.ok(sorted.at(-1) - sorted[0] <= 1n, `${positioned ? 'with' : 'without'} a position: ${[...shown]}`);
  }
});

test('the payment of an ended market is computed from one answer of the node', async () => {
  const told = new Set();
  for (let from = 0; from <= ANSWERS; from += 1) {
    const {accounts, markets: [selected], node} = world({graduated: true, supply: 1_000_000n});
    accounts.get(selected.market).data[4] = 2;
    accounts.get(selected.maker).data.writeBigUInt64LE(10_000_000n, 104);
    moves(node, new Map([doubled(accounts, selected.maker, [104]), doubled(accounts, selected.shareMint, [36])]), from);
    await assert.rejects(transaction({...COIN, terms: selected.terms, epoch: selected.epoch}, node, WALLET, 'redeem', {shares: 500_000n}),
      error => Boolean(told.add(error.message)));
  }
  assert.deepEqual([...told], ['name the least you take (--min): now 500000 shares pay 5000000']);
});

test('what a curve pays now is computed from one answer of the node', async () => {
  const told = [];
  for (let from = 0; from <= ANSWERS; from += 1) {
    const {accounts, markets: [selected], node} = world({supply: 1_000_000n});
    const {data} = accounts.get(selected.curve);
    data.writeBigUInt64LE(5_000_000n, 200);
    const large = new Map([doubled(accounts, selected.curve, [200]), doubled(accounts, selected.shareMint, [36])]);
    large.get(selected.curve).data.writeBigUInt64LE(data.readBigUInt64LE(192) - 1_000_000n, 192);
    moves(node, large, from);
    await transaction({...COIN, terms: selected.terms, epoch: selected.epoch}, node, WALLET, 'sell', {shares: 1_000_000n})
      .then(() => assert.fail('no minimum was named'), error => told.push(error.message));
  }
  assert.match(told[0], /now 1000000 shares are paid \d+/);
  // Only the later and the earlier state are told, never a mixture.
  assert.deepEqual([...new Set(told)].sort(), [...new Set([told[0], told.at(-1)])].sort());
});

test('what a holder gets for all shares is computed from the shares of the same answer', async () => {
  const outcomes = {
    sell: {graduated: false, set: (accounts, selected) => accounts.get(selected.curve).data.writeBigUInt64LE(5_000_000n, 200)},
    redeem: {graduated: true, set: (accounts, selected) => {
      accounts.get(selected.market).data[4] = 2;
      accounts.get(selected.maker).data.writeBigUInt64LE(10_000_000n, 104);
    }},
    'request-redeem': {graduated: true, set: (accounts, selected) => accounts.get(selected.maker).data.writeBigUInt64LE(100_000_000n, 104)},
    'request-redeem with a position': {graduated: true, set: (accounts, selected) => fundPosition(accounts, selected, 200n, 1_000n)},
  };
  for (const [name, {graduated, set}] of Object.entries(outcomes)) {
    const command = name.split(' ')[0];
    const told = [];
    for (let from = 0; from <= ANSWERS; from += 1) {
      const {accounts, markets: [selected], node} = world({graduated, supply: 1_000_000n});
      set(accounts, selected);
      const large = new Map([doubled(accounts, selected.shareMint, [36]), doubled(accounts, selected.userShares, [64])]);
      if (!graduated) {
        large.set(...doubled(accounts, selected.curve, [200]));
        large.get(selected.curve).data.writeBigUInt64LE(accounts.get(selected.curve).data.readBigUInt64LE(192) - 1_000_000n, 192);
      }
      moves(node, large, from);
      const args = command === 'request-redeem' ? {slippage: '100', nonce: 8} : {};
      told.push(await transaction({...COIN, terms: selected.terms, epoch: selected.epoch}, node, WALLET, command, args)
        .then(({summary}) => [summary.at(-1).shares, summary.at(-1).atCurrentMark.paymentUsdcBaseUnits].join(), error => error.message));
    }
    assert.match(told[0], command === 'request-redeem' ? /^2000000,[1-9]/ : /now 2000000 shares/, name);
    assert.match(told.at(-1), command === 'request-redeem' ? /^1000000,[1-9]/ : /now 1000000 shares/, name);
    assert.deepEqual([...new Set(told)].sort(), [told[0], told.at(-1)].sort(), name);
  }
});

test('a summary tells the request that its own reading showed, or the command stops', async () => {
  // Every field of a request that says what it is for: another value is another request, although its number is the same.
  const others = {kind: [9, 0n, 1], flags: [10, 0n, 1], amount: [144, 300n], 'least payment': [152, 7n], 'slot of filing': [160, 77n], 'largest loss': [200, 5n]};
  for (const [command, state] of [['execute', 0], ['cancel', 0], ['collect', 3]]) {
    for (const positioned of command === 'execute' ? [true, false] : [false]) {
      for (const [field, change] of Object.entries(command === 'collect' ? {owed: [184, 9n]} : others)) {
        // Read as chosen `shown` times, then as another; or another one in the simulation alone.
        for (const shown of positioned ? [1, 2, 'simulation'] : command === 'execute' ? [1, 2] : [1]) {
          const {accounts, markets: [selected], node} = world({graduated: true, supply: 1_000_000n});
          if (positioned) fundPosition(accounts, selected, 200n, 1_000n);
          pendingRequest(accounts, selected);
          accounts.set(ata(SITE.quoteMint), record(SOL_TOKEN_PROGRAM, 165, '', [[0, SITE.quoteMint], [32, WALLET]], [[108, 1, 1]]));
          const at = pda(SITE.wrapper, 'lprq', keyBytes(selected.pool), keyBytes(WALLET), le(8, 4));
          const {owner, data} = accounts.get(at);
          data[11] = state;
          const other = Buffer.from(data);
          le(change[1], change[2] ?? 8).copy(other, change[0]);
          let reads = 0;
          const {load, simulate} = node;
          node.load = async keys => {
            const late = keys.includes(at) && shown !== 'simulation' && reads++ >= shown;
            return (await load(keys)).map((found, i) => (late && keys[i] === at ? {owner, data: other} : found));
          };
          node.simulate = async (instructions, wallet, addresses = []) => {
            const answer = await simulate(instructions, wallet, addresses);
            const late = shown === 'simulation' || reads >= shown;
            return {...answer, accounts: answer.accounts.map((found, i) => (late && addresses[i] === at ? other : found))};
          };
          await assert.rejects(transaction(COIN, node, WALLET, command, {market: selected.market, nonce: 8}),
            /request 8, which this command began with, is gone/, `${command} ${positioned} ${field} ${shown}`);
        }
      }
    }
  }
});

test('the part of a close that the pool takes is told only from the position that the same simulation starts with', async () => {
  for (const [asserted, message] of [[null, /the pool takes 1 of these 100 contracts now/], [1450, /ask again/]]) {
    const {markets: [selected], node} = world({graduated: true});
    const simulate = node.simulate;
    node.simulate = async (instructions, ...rest) => {
      const first = instructions.findIndex(ix => ix.programId === SITE.wrapper && ix.data[0] === 17);
      const trade = instructions.findIndex(ix => ix.programId === SITE.core && ix.data[0] === 23);
      return asserted && first >= 0 && first < trade ? {code: asserted, accounts: []} : simulate(instructions, ...rest);
    };
    await assert.rejects(transaction(COIN, node, WALLET, 'close', {market: selected.market, portfolio: PORTFOLIO, limit: 1n}), message);
  }
});

test('a position is told with the contracts and the mark of the state that its portfolio is told in', async () => {
  const {accounts, markets: [selected], node} = world({graduated: true});
  const simulate = node.simulate;
  node.simulate = async (instructions, wallet, addresses) => {
    const answer = await simulate(instructions, wallet, addresses);
    if (!addresses.includes(PORTFOLIO)) return answer;
    // Behind the refresh the mark is another one and half the contracts of the side are gone.
    return {...answer, accounts: answer.accounts.map((data, i) => {
      if (addresses[i] !== selected.market) return data;
      const then = Buffer.from(data);
      then.writeBigUInt64LE(3_000_000n, 280);
      for (const at of [320, 328]) then.writeBigUInt64LE(50n, at);
      return then;
    })};
  };
  const site = {...COIN, terms: selected.terms, epoch: selected.epoch};
  const row = (await holdings(site, node, WALLET)).find(found => found.holding === 'position' && found.market === selected.market);
  assert.deepEqual([row.markPrice, row.amount], [3_000_000n, 50n]);
});

test('figures beside a request say when anybody but its owner has to wait for a nearer price', async () => {
  for (const [lookPrice, waits] of [[2_500_000n, false], [25_000_000n, true]]) {
    const {accounts, markets: [selected], node} = world({graduated: true});
    fundPosition(accounts, selected, 200n, 1_000n);
    accounts.get(selected.maker).data[137] = 1;
    accounts.get(selected.price).data.writeBigUInt64LE(lookPrice, 216);
    const {summary} = await transaction(COIN, node, WALLET, 'request-deposit', {market: selected.market, nonce: 8, amount: 1_000_000n, slippage: '100'});
    const told = summary.at(-1).atCurrentMark.othersWait;
    if (waits) assert.match(told, /too far from the mark for anybody but the owner.*its owner can execute it now/); else assert.equal(told, undefined);
    assert.match(summary.at(-1).waiting, /near the mark; its owner can at any price within those limits/);
  }
});

/** A close of one of `positions` positions on a price of two Raydium AMM v4 pools. `reducing`: the pool holds the other
 * side, so that the close only takes it down. `shared`: how many of the other markets name
 * the price account of the closed one. `others`: how many more of them have a price of their own, of one pool. `age`: the slots since the
 * last recorded look of the closed market's price, after which the node asks for a new one as the matcher does.
 * `sourceless`: a source that the node takes no new look of. */
function closing({positions = 6, others = 0, shared = 0, reducing = true, sourceless = false, age = 1n} = {}) {
  const made = world({graduated: true});
  const {accounts, markets: [selected, other], node} = made;
  const {data} = accounts.get(PORTFOLIO);
  if (positions === 1) data.fill(0, 136 + 96, 136 + 2 * 96);
  const keys = [selected.market, other.market];
  for (let i = 0; i < positions - 2; i += 1) {
    const key = address(120 + i);
    const market = Buffer.from(accounts.get(other.market).data);
    market.writeBigUInt64LE(BigInt(10 + i), 8);
    accounts.set(key, {owner: SITE.core, data: market});
    keys.push(key);
    const leg = 136 + (2 + i) * 96;
    data[leg] = 1;
    data[leg + 1] = 1;
    data.writeBigUInt64LE(BigInt(10 + i), leg + 8);
    putKey(data, leg + 16, key);
    data.writeBigUInt64LE(100n, leg + 48);
  }
  const held = accounts.get(selected.maker).data;
  if (reducing) {
    held[136] = 1;
    held[137] = 2;
    held.writeBigUInt64LE(selected.marketId, 144);
    putKey(held, 152, selected.market);
    held.writeBigUInt64LE(1_000n, 184);
  }
  const RAYDIUM_V4 = '675kPX9MHTjS2zt1qfr1NYHuzeLXfQM9H24wFSUt1Mp8';
  const prices = keys.slice(0, 1 + shared + others).map((market, i) => {
    const [adapter, price] = [address(130 + i), i > shared ? address(140 + i) : selected.price];
    const pools = [0, 1].map(j => {
      const pool = address(150 + 2 * i + j);
      accounts.set(pool, record(RAYDIUM_V4, 752, '', [336, 368, 464].map((at, k) => [at, address(170 + 6 * i + 3 * j + k)])));
      return pool;
    });
    putKey(accounts.get(market).data, 48, oracleAuthorityAddress(SITE.adapterProgram, adapter));
    accounts.set(adapter, record(SITE.adapterProgram, 464, 0x5044414f, [[40, market], [72, price]]));
    if (!i || i > shared) {
      accounts.set(price, record(PRICE_PROGRAM, 304, '', [[136, pools[0]], [168, pools[1]]],
        [[0, 0xcdf47e9d6323f122n], [8, i ? 0 : 1, 1], [216, 2_500_000n]]));
    }
    return price;
  });
  node.clock = async () => ({slot: 1_000n, now: 0n});
  const looks = ix => ix.programId === PRICE_PROGRAM && ix.keys[0].pubkey === prices[0];
  const simulate = node.simulate;
  node.simulate = (instructions, wallet, addresses) => {
    if (sourceless && instructions.some(ix => ix.programId === PRICE_PROGRAM)) return {code: 30, accounts: []};
    const trade = instructions.some(ix => ix.programId === SITE.core && ix.data[0] === 23);
    if (!trade && !addresses.length) return {code: null, accounts: []};
    if (trade && !instructions.some(looks) && age > 0n && age <= 150n) return {code: 1702, accounts: []};
    return simulate(instructions, wallet, addresses);
  };
  const close = site => transaction(site, node, WALLET, 'close', {market: selected.market, portfolio: PORTFOLIO, amount: 1n, limit: 101n});
  const carries = built => built.instructions.some(looks);
  /** The least that a close with the new look can consist of: its own look, the check, the refreshes and the trade, and
   * the two assertions where the close adds to the pool. */
  const least = built => built.instructions.filter(ix => (ix.programId === PRICE_PROGRAM ? looks(ix)
    : ix.programId !== SITE.adapterProgram && (ix.programId !== SITE.wrapper || (!reducing && ix.data.length > 40))));
  return {...made, selected, close, carries, least};
}

/** `COIN` with the lookup table that the client itself makes for the market, at the address `address(200)`. */
async function withTable({accounts, node, selected}) {
  const {instructions} = await transaction(COIN, node, WALLET, 'lookup-table', {market: selected.market});
  const listed = instructions.slice(1).flatMap(ix => Array.from({length: (ix.data.length - 12) / 32},
    (_, i) => ix.data.subarray(12 + 32 * i, 44 + 32 * i)));
  const head = Buffer.alloc(56);
  head.writeUInt32LE(1, 0);
  head.writeBigUInt64LE((1n << 64n) - 1n, 4);
  accounts.set(address(200), {owner: ALT_PROGRAM, data: Buffer.concat([head, ...listed])});
  return {...COIN, lookupTable: address(200)};
}

test('a close carries the new look of its price in every form it takes, through the table first', async () => {
  const bare = closing();
  const without = await bare.close(COIN);
  assert.ok(bare.carries(without), 'the look goes with the close');
  assert.equal(without.unlooked, undefined);
  // without a table the packet holds the look only where the two assertions go
  assert.ok(without.summary.some(line => line.binds));
  const tabled = closing();
  const built = await tabled.close(await withTable(tabled));
  assert.ok(tabled.carries(built), 'the look goes with the close');
  assert.equal(built.tables?.length, 1);
  assert.ok(!built.summary.some(line => line.binds), 'the table comes before the assertions are given up');
});

test('a close that the pool does not take at its price says why and what helps', async () => {
  const refused = async (code, {ending = false} = {}) => {
    const made = closing({positions: 1});
    if (ending) made.accounts.get(made.selected.market).data[LAYOUTS.market.status[1]] = STATUS.windDown;
    const {simulate} = made.node;
    made.node.simulate = (instructions, ...rest) => (instructions.some(ix => ix.programId === SITE.core && ix.data[0] === 23)
      ? {code, accounts: []} : simulate(instructions, ...rest));
    // a refusal that passes is told beside the price steps alone
    return made.close(COIN).then(built => built.closesNothing, error => error.message);
  };
  assert.match(await refused(106), /no current price.*send it again after a new price/);
  // one that lasts builds nothing
  assert.match(await refused(106, {ending: true}), /^the market is winding down.*use `clear`/);
  assert.match(await refused(130), /too far from the pool price.*caught up/);
});

test('another market\'s look and a table that is not in use never cost the close its own look', async () => {
  // one other market on a pool price too, no table: one look more than the packet holds beside the close
  for (let positions = 2; positions <= 6; positions += 1) {
    const many = closing({positions, others: 1});
    assert.ok(many.carries(await many.close(COIN)), `${positions} positions`);
  }
  // a configured table that is being deactivated
  const made = closing();
  const {lookupTable} = await withTable(made);
  made.accounts.get(lookupTable).data.writeBigUInt64LE(5n, 4);
  assert.ok(made.carries(await made.close({...COIN, lookupTable})));
});

test('markets on one price account take one look of it between them', async () => {
  for (const age of [0n, 1n, 150n, 151n]) {
    // eight positions, three markets on the closed market's two pools, no table
    const made = closing({positions: 8, shared: 2, age});
    const built = await made.close(COIN);
    assert.equal(built.instructions.filter(ix => ix.programId === PRICE_PROGRAM).length, 1, `age ${age}`);
    assert.equal(built.unlooked, undefined);
  }
});

/**
 * The first pool of the price account at `price` as a DLMM pool whose active bin is `bins[n]` at its n-th reading, the last
 * from then on, each reading of the node at the slot `slots[n]`. `array(bin)` is the bin array that a look of that bin names.
 */
function movingBin({accounts, node}, price, bins, slots = bins.map((_, i) => 100n + BigInt(i))) {
  const address_ = address(230);
  const at = bin => {
    const made = record(DLMM_PROGRAM, 904, '', [[152, address(231)], [184, address(232)]]);
    made.data.writeInt32LE(bin, 76);
    return made;
  };
  accounts.set(address_, at(bins[0]));
  const source = accounts.get(price).data;
  putKey(source, 136, address_);
  source[233] = VENUE.meteoraDlmm;
  let reads = 0;
  const {load} = node;
  node.load = async keys => {
    const found = await load(keys);
    if (!keys.includes(address_)) return found;
    const n = Math.min(reads++, bins.length - 1);
    return Object.assign(found.map((account, i) => (keys[i] === address_ ? at(bins[n]) : account)), {slot: slots[n]});
  };
  return {array: bin => binArrayAddress({address: address_, data: at(bin).data}), reads: () => reads};
}
const looksIn = instructions => instructions.filter(ix => ix.programId === PRICE_PROGRAM);
/** Whether a look names the account. */
const names = (look, key) => look.keys.some(meta => meta.pubkey === key);

test('a pool that moves between two readings leaves one look of its price account in the close, from the newest slot', async () => {
  for (const [bins, slots, newest] of [
    // moved ahead of the second reading, and behind it
    [[69, 70], undefined, 70], [[69, 69, 70], undefined, 69],
    // a second answer of an older slot does not undo the first
    [[70, 69], [101n, 100n], 70],
  ]) {
    for (const age of [0n, 1n, 150n, 151n]) {
      const made = closing({positions: 8, shared: 2, age});
      const pool = movingBin(made, made.selected.price, bins, slots);
      const built = await made.close(COIN);
      const looks = looksIn(built.instructions);
      const named = `${bins} age ${age}`;
      assert.equal(looks.length, 1, named);
      assert.ok(names(looks[0], pool.array(newest)), `the bin array of the newest reading: ${named}`);
      assert.equal(built.unlooked, undefined, named);
    }
  }
});

test('what the node refuses because the pool has moved since the build is built once more, from a new reading', async t => {
  for (const send of [false, true]) {
    let moveAt = Infinity, simulations = 0;
    const setUp = () => {
      const line = commandLine(t);
      const pool = record(DLMM_PROGRAM, 904, '', [[152, address(231)], [184, address(232)]]);
      pool.data.writeInt32LE(69, 76);
      line.accounts.set(address(230), pool);
      const source = line.accounts.get(line.selected.price).data;
      source[8] = 0;
      putKey(source, 136, address(230));
      source[233] = VENUE.meteoraDlmm;
      const array = () => keyBytes(binArrayAddress({address: address(230), data: pool.data}));
      // the program takes a look only with the bin array of the bin that the pool stands at
      const simulate = line.rpc.simulate;
      line.rpc.simulate = async (wire, options) => {
        if (++simulations === moveAt) pool.data.writeInt32LE(70, 76);
        return Buffer.from(wire).includes(array()) ? simulate(wire, options) : refusedWith(1470, options);
      };
      return {line, pool, array};
    };
    // counted first: the simulation behind the build is the last one of a run
    const still = setUp();
    assert.equal(await still.line.go('execute'), 0);
    [moveAt, simulations] = [simulations, 0];
    const {line, array} = setUp();
    assert.equal(await line.go('execute', ...(send ? ['--send'] : [])), 0, `send ${send}`);
    assert.match(line.notes.join('\n'), /built once more from a new reading/);
    assert.equal(line.printed.at(-1).sent, send);
    assert.ok(array().length);
    assert.deepEqual(line.sent, send ? ['execute'] : []);
  }
});

test('every close fits its packet and carries its own look wherever one form with it does', async () => {
  const seen = {looked: 0, unlooked: 0, refused: 0};
  for (let positions = 1; positions <= 8; positions += 1) {
    for (const [shared, others] of [...new Set([0, Math.min(2, positions - 1)].flatMap(shared =>
      [0, Math.min(1, positions - 1 - shared), positions - 1 - shared].map(others => `${shared} ${others}`)))]
      .map(pair => pair.split(' ').map(Number))) {
      for (const reducing of [true, false]) {
        // what the close consists of at least, with the table that holds its market
        const whole = closing({positions, others, shared, reducing});
        const {lookupTable} = await withTable(whole);
        const least = whole.least(await whole.close({...COIN, lookupTable}));
        const listed = whole.accounts.get(lookupTable).data;
        for (const state of ['ok', 'deactivated', 'missing']) {
          for (const age of [0n, 1n, 150n, 151n]) {
            const made = closing({positions, others, shared, reducing, age});
            const data = Buffer.from(listed);
            if (state === 'deactivated') data.writeBigUInt64LE(5n, 4);
            if (state !== 'missing') made.accounts.set(lookupTable, {owner: ALT_PROGRAM, data});
            const named = JSON.stringify({positions, others, shared, reducing, state, age: String(age)});
            const holds = fits(least, WALLET, 0, state === 'ok' ? [{key: lookupTable, addresses: decodeLookupTable(data)}] : undefined);
            let built;
            try {
              built = await made.close({...COIN, lookupTable});
            } catch (error) {
              assert.match(error.message, /does not fit in one transaction with the new look/, named);
              assert.ok(!holds, `a form with the look fits: ${named}`);
              seen.refused += 1;
              continue;
            }
            assert.ok(fits(built.instructions, WALLET, 0, built.tables), named);
            assert.equal(made.carries(built), holds, `the selected look: ${named}`);
            const trade = built.instructions.find(ix => ix.programId === SITE.core && ix.data[0] === 23);
            assert.deepEqual(orderOf(trade.data, 0), {contracts: 1n, limit: 101n}, named);
            seen[made.carries(built) ? 'looked' : 'unlooked'] += 1;
          }
        }
      }
    }
  }
  assert.ok(seen.looked > 100 && seen.unlooked > 0 && seen.refused > 0, JSON.stringify(seen));
});

test('a look that does not fit and a source that gives none are two answers', async () => {
  const full = closing({positions: 8, reducing: false});
  await assert.rejects(full.close(COIN), /does not fit in one transaction with the new look of the pool price/);
  const silent = closing({sourceless: true, age: 151n});
  const built = await silent.close(COIN);
  assert.ok(!silent.carries(built));
  assert.ok(built.summary.some(line => /no new look of the pool price can be taken now/.test(line.does ?? '')));
});

test('a new lookup table is funded as the one account that it is', async () => {
  const made = closing();
  const {funding, summary} = await transaction(COIN, made.node, WALLET, 'lookup-table', {market: made.selected.market});
  const added = summary.reduce((sum, {does}) => sum + Number(/^adds (\d+) addresses/.exec(does)?.[1] ?? 0), 0);
  assert.ok(added > 0);
  assert.deepEqual(funding.map(({lamports}) => lamports), [await made.node.rent(56 + 32 * added)]);
});
