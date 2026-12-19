// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// The claim command: it builds the 20-account Claim for a flat, settled vault and refuses, with the reason and the
// holder's options, when the vault holds a position or unsettled PnL. Also the refusal texts and transaction sizes.
import assert from 'node:assert/strict';
import {test} from 'node:test';
import {ix} from '../../protocol/generations/curve-first-1/release/rehearse-market.mjs';
import {Keypair, compileV0, decodeBase58, signTransaction} from '../lib/solana.mjs';
import {CLAIM_CU_LIMIT, claimDecision, explainRefusal, vaultPosition} from '../lib/claim.mjs';
import {GRADUATE_CU_LIMIT, associatedTokenAddress, build, bringupRecord, curveFor, devnetDeployment, dexVaultOf, marketFeedFor, migrationFor, recordFor, tableKeys} from '../lib/perpup.mjs';
import {COMMANDS} from '../perpup.mjs';
import {MINT, commandContext, curveImage, decodeMessage, marketImage, portfolioImage, printed, tokenImage} from './helpers.mjs';

const ids = devnetDeployment();
const P = {...ids, dexVault: dexVaultOf(ids)};
const c = curveFor(ids, MINT);
const m = migrationFor(ids, c);
const feed = marketFeedFor(ids, MINT);
const treasury = ids.treasuryAccount;
const holderOf = owner => ({owner, shares: associatedTokenAddress(owner, c.shares), quote: associatedTokenAddress(owner, ids.quoteMint)});
const FLAT = {totalIm: 0n, open: false, pendingPnl: 0n};
const ACTIVE = 0; const WIND_DOWN = 1; const RESOLVED = 2;
const openVault = () => portfolioImage({totalIm: 55_000_000n, leg: {market: m.market}});
const clearedWithPnl = () => portfolioImage({leg: {market: m.market, side: 0, rawBasis: 0n, posPnl: 12_345n}});
const shape = list => list.map(i => [i.programId, [...i.data], i.keys.map(k => k.pubkey)]);

test('the vault position is read from the portfolio header and its legs', () => {
  assert.deepEqual(vaultPosition(portfolioImage()), FLAT);
  assert.deepEqual(vaultPosition(portfolioImage({totalIm: 9n, leg: {market: m.market, posPnl: 4n}})), {totalIm: 9n, open: true, pendingPnl: 4n});
  assert.deepEqual(vaultPosition(portfolioImage({leg: {market: m.market}})), {totalIm: 0n, open: true, pendingPnl: 0n});
  assert.deepEqual(vaultPosition(clearedWithPnl()), {totalIm: 0n, open: false, pendingPnl: 12_345n}, 'a cleared leg with PnL awaiting ClaimResolved');
});

test('the claim decision: flat and settled goes ahead, a position or unsettled PnL is refused with the options', () => {
  const decide = (vault, status, opts = {}) => claimDecision({vault, status, mint: MINT, withLegs: false, forfeitPnl: false, ...opts});
  for (const status of [ACTIVE, WIND_DOWN, RESOLVED, null]) assert.deepEqual(decide(FLAT, status), {refuse: null, notes: []});
  for (const vault of [{totalIm: 5n, open: true, pendingPnl: 0n}, {totalIm: 5n, open: false, pendingPnl: 0n}, {totalIm: 0n, open: true, pendingPnl: 0n}]) {
    const active = decide(vault, ACTIVE, {forfeitPnl: true}).refuse;
    assert.match(active, /vault portfolio holds a position/);
    assert.match(active, /wait/i);
    assert.match(active, /Oracle Adapter crank, Core RefreshLeg of the vault portfolio and the 22-account Claim/);
    assert.match(active, /docs\/EXITS\.md C/);
    assert.match(active, /once the mark is stale, wind the market down.*docs\/EXITS\.md B/);
    // In wind-down the Adapter crank is refused (the market is not Active) and the Vault asks for no feed.
    const winding = decide(vault, WIND_DOWN, {forfeitPnl: true}).refuse;
    assert.match(winding, /winding down/);
    assert.match(winding, /Core RefreshLeg of the vault portfolio and the 22-account Claim, without an Oracle Adapter crank/);
    assert.match(winding, /resolve-market/);
    assert.doesNotMatch(winding, /once the mark is stale/);
  }
  const pnl = {totalIm: 0n, open: false, pendingPnl: 12_345n};
  assert.match(decide(pnl, RESOLVED).refuse, /12345 atoms.*claim-resolved JUPyiwrYJFskUPiHa7hkeR8VUtAeFoSYbKedZNsDvCN.*--forfeit-pnl/);
  assert.match(decide(pnl, WIND_DOWN).refuse, /12345 atoms.*resolve-market.*--forfeit-pnl/);
  for (const status of [WIND_DOWN, RESOLVED]) {
    const forfeited = decide(pnl, status, {forfeitPnl: true});
    assert.equal(forfeited.refuse, null);
    assert.match(forfeited.notes.join(' '), /--forfeit-pnl.*12345 atoms/);
  }
  // In an active market, or after the market account was closed, pending PnL is announced but does not stop the claim.
  for (const status of [ACTIVE, null]) {
    const d = decide(pnl, status);
    assert.equal(d.refuse, null);
    assert.match(d.notes.join(' '), /12345 atoms of positive PnL/);
  }
  // --with-legs is the manual form: never refused, always told what the caller must add.
  const manual = decide({totalIm: 5n, open: true, pendingPnl: 7n}, WIND_DOWN, {withLegs: true});
  assert.equal(manual.refuse, null);
  assert.match(manual.notes.join(' '), /--with-legs.*RefreshLeg.*in an active market the Oracle Adapter crank before it.*same transaction/);
  assert.match(manual.notes.join(' '), /can still execute on its own.*burns the shares/);
  assert.match(manual.notes.join(' '), /7 atoms of positive PnL/);
});

test('refusals of a claim are explained with the program and code that raised them', () => {
  assert.match(explainRefusal(510), /Vault 510.*initial margin.*fifth/);
  assert.match(explainRefusal(108), /Core 108.*free capital/);
  assert.match(explainRefusal(107), /Core 107.*initial margin/);
  assert.match(explainRefusal(509), /Vault 509.*mark.*feed/);
  assert.match(explainRefusal(122), /Core 122.*stale or no longer matches the market.*after the latest oracle step/);
  assert.match(explainRefusal(126), /Core 126.*slot/);
  assert.match(explainRefusal(300), /Adapter 300.*60 s/);
  assert.equal(explainRefusal(4242), null);
  assert.equal(explainRefusal('{"x":1}'), null);
});

/** A command context holding a graduated curve, a market and a vault portfolio. */
async function claimContext({vault, market, simulation, opts = {}}) {
  const t = await commandContext({opts: {'min-quote': '3', ...opts}, simulation});
  const holder = holderOf(t.wallet.publicKey);
  const table = Buffer.alloc(56 + 32 * 11);
  tableKeys(ids).forEach((a, i) => decodeBase58(a, 32).copy(table, 56 + 32 * i));
  Object.assign(t.accounts, {
    [c.curve]: {owner: ids.launch, data: curveImage({phase: 2})},
    [holder.shares]: {owner: 'token', data: tokenImage(7n)},
    [m.portfolio]: {owner: ids.core, data: vault},
    [ids.globalTable]: {owner: 'alt', data: table},
  });
  if (market) t.accounts[m.market] = {owner: ids.core, data: market};
  return {...t, holder, tables: [{key: ids.globalTable, addresses: tableKeys(ids)}]};
}
const prefix = holder => [build.computeLimit(CLAIM_CU_LIMIT), build.createAta(holder.owner, holder.owner, ids.quoteMint)];

test('claim on a flat, settled vault sends the 20-account Claim, decided from one read of portfolio and market', async () => {
  for (const market of [marketImage(), marketImage({status: RESOLVED}), null]) {
    const t = await claimContext({vault: portfolioImage(), market});
    await printed(() => COMMANDS.claim(t.cx, [MINT, 'all']));
    assert.deepEqual(t.reads.filter(r => r.length > 1), [[m.portfolio, m.market]]);
    const sent = decodeMessage(t.sims[0].wire.subarray(65), t.tables);
    assert.deepEqual(shape(sent), shape([...prefix(t.holder), ix.claim(P, t.holder, c, m, treasury, 7n, 3n, null)]));
    assert.equal(sent.at(-1).keys.length, 20);
  }
});

test('claim refuses to build while the vault holds a position, and nothing is simulated', async () => {
  for (const status of [ACTIVE, WIND_DOWN]) {
    const t = await claimContext({vault: openVault(), market: marketImage({status}), opts: {send: true, 'forfeit-pnl': true}});
    await assert.rejects(COMMANDS.claim(t.cx, [MINT, 'all']), /vault portfolio holds a position \(initial margin 55000000 atoms\).*does not build/s);
    assert.equal(t.sims.length, 0);
  }
});

test('claim refuses while the vault has unsettled PnL in wind-down or resolved state, unless --forfeit-pnl', async () => {
  for (const [status, want] of [[RESOLVED, /claim-resolved/], [WIND_DOWN, /resolve-market/]]) {
    const t = await claimContext({vault: clearedWithPnl(), market: marketImage({status})});
    await assert.rejects(COMMANDS.claim(t.cx, [MINT, 'all']), e => want.test(e.message) && /12345 atoms/.test(e.message) && /--forfeit-pnl/.test(e.message));
    assert.equal(t.sims.length, 0);
    const forced = await claimContext({vault: clearedWithPnl(), market: marketImage({status}), opts: {'forfeit-pnl': true}});
    const out = (await printed(() => COMMANDS.claim(forced.cx, [MINT, 'all']))).join('\n');
    assert.match(out, /--forfeit-pnl.*12345 atoms/);
    assert.equal(decodeMessage(forced.sims[0].wire.subarray(65), forced.tables).at(-1).keys.length, 20);
  }
  const active = await claimContext({vault: clearedWithPnl(), market: marketImage()});
  assert.match((await printed(() => COMMANDS.claim(active.cx, [MINT, 'all']))).join('\n'), /12345 atoms of positive PnL/);
  assert.equal(active.sims.length, 1);
});

test('--with-legs stays the manual 22-account form and says what the caller must add', async () => {
  const t = await claimContext({vault: openVault(), market: marketImage(), opts: {'with-legs': true, 'accept-zero': true}});
  const out = (await printed(() => COMMANDS.claim(t.cx, [MINT, 'all']))).join('\n');
  assert.match(out, /--with-legs.*RefreshLeg.*in an active market the Oracle Adapter crank before it.*same transaction/);
  const sent = decodeMessage(t.sims[0].wire.subarray(65), t.tables);
  const want = ix.claim(P, t.holder, c, m, treasury, 7n, 3n, feed); want.data[17] = 1;
  assert.deepEqual(shape(sent), shape([...prefix(t.holder), want]));
  assert.equal(sent.at(-1).keys.length, 22);
  assert.deepEqual(sent.at(-1).keys.slice(20).map(k => k.pubkey), [m.ctx, feed]);
});

test('a refused claim simulation is explained by its code', async () => {
  const t = await claimContext({vault: portfolioImage(), market: marketImage(), simulation: {err: {InstructionError: [2, {Custom: 510}]}, logs: [], accounts: null}});
  let result;
  const out = (await printed(async () => { result = await COMMANDS.claim(t.cx, [MINT, 'all']); })).join('\n');
  assert.equal(result.refused, 510);
  assert.match(out, /simulation refused with 510/);
  assert.match(out, /Vault 510.*initial margin/);
});

test('transaction sizes with the published lookup table; Graduate loads ten of its eleven keys', () => {
  const payer = Keypair.generate();
  const holder = holderOf(payer.publicKey);
  const tables = [{key: ids.globalTable, addresses: bringupRecord().accounts.lookupTable.keys}];
  assert.deepEqual(tables[0].addresses, tableKeys(ids));
  const compiled = ixs => compileV0(ixs, payer.publicKey, Keypair.generate().publicKey, tables);
  const size = ixs => signTransaction(compiled(ixs), [payer]).wire.length;
  const ev = {a: recordFor(ids, MINT, 1), b: recordFor(ids, MINT, 2), feed};
  const graduate = [build.computeLimit(GRADUATE_CU_LIMIT), build.aggregate(ids, payer.publicKey, ev.feed, ev.a, ev.b), build.graduate(ids, payer.publicKey, c, m, ev)];
  assert.equal(compiled(graduate).lookedUp, 10);
  assert.ok(!graduate.flatMap(i => [i.programId, ...i.keys.map(k => k.pubkey)]).includes(ids.splitter), 'the fee splitter is no account of Graduate');
  assert.equal(size(graduate), 837);
  const flat = [...prefix(holder), build.claim(ids, holder, c, m, treasury, 7n, 3n)];
  assert.deepEqual([size(flat), compiled(flat).lookedUp], [717, 8]);
  const withLegs = [...prefix(holder), build.claim(ids, holder, c, m, treasury, 7n, 3n, feed)];
  assert.deepEqual([size(withLegs), compiled(withLegs).lookedUp], [783, 8]);
});
