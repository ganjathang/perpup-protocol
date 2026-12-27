// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import {createPublicKey, verify} from 'node:crypto';
import {test} from 'node:test';
import {findProgramAddress as publisherPda} from '../../protocol/generations/curve-first-1/publisher/src/message.mjs';
import {Connection, Keypair, compactU16, compileLegacy, compileV0, decodeBase58, encodeBase58, findProgramAddress, signTransaction} from '../lib/solana.mjs';
import {associatedTokenAddress, build, curveFor, decodeCurveAccount, devnetDeployment, dexVaultOf, migrationFor, tableKeys} from '../lib/perpup.mjs';
import {parseArgs} from '../perpup.mjs';
import {MINT, commandContext, curveImage, decodeMessage, mintImage, portfolioImage, printed} from './helpers.mjs';

const k = () => Keypair.generate().publicKey;
const sample = () => {
  const payer = Keypair.generate(); const other = Keypair.generate();
  const [a, b, c, prog1, prog2] = [k(), k(), k(), k(), k()];
  return {payer, other, a, b, c, prog1, prog2, ixs: [
    {programId: prog1, keys: [{pubkey: a, isSigner: false, isWritable: true}, {pubkey: other.publicKey, isSigner: true, isWritable: false}, {pubkey: b, isSigner: false, isWritable: false}], data: Buffer.from([1, 2])},
    {programId: prog2, keys: [{pubkey: b, isSigner: false, isWritable: true}, {pubkey: c, isSigner: false, isWritable: false}, {pubkey: payer.publicKey, isSigner: true, isWritable: true}], data: Buffer.alloc(0)},
  ]};
};
const expectFlags = (ixs, decoded) => {
  assert.equal(decoded.length, ixs.length, 'instruction count');
  decoded.forEach((d, i) => assert.equal(d.keys.length, ixs[i].keys.length, `account count of instruction ${i}`));
  // Flags may be raised by another instruction's use of the same key; compare with the strongest use.
  const strongest = new Map();
  for (const ix of ixs) for (const m of ix.keys) { const s = strongest.get(m.pubkey) ?? {s: false, w: false}; strongest.set(m.pubkey, {s: s.s || m.isSigner, w: s.w || m.isWritable}); }
  decoded.forEach((d, i) => {
    assert.equal(d.programId, ixs[i].programId);
    assert.deepEqual(d.data, ixs[i].data);
    d.keys.forEach((m, j) => {
      assert.equal(m.pubkey, ixs[i].keys[j].pubkey);
      const want = strongest.get(m.pubkey);
      assert.equal(m.isSigner, want.s, `signer ${j}`);
      assert.equal(m.isWritable, want.w, `writable ${j}`);
    });
  });
};

test('base58 round trip, leading zeros and size checks', () => {
  for (const bytes of [Buffer.alloc(32), Buffer.from([0, 0, 1]), Buffer.alloc(32, 255)]) assert.deepEqual(decodeBase58(encodeBase58(bytes)), bytes);
  assert.equal(encodeBase58(Buffer.alloc(32)), '11111111111111111111111111111111');
  assert.throws(() => decodeBase58('0OIl'), /not base58/);
  assert.throws(() => decodeBase58('111', 32), /expected 32 bytes/);
});

test('program addresses equal the publisher implementation', () => {
  for (let i = 0; i < 20; i += 1) {
    const program = k(); const seeds = [Buffer.from('curv'), decodeBase58(k(), 32)];
    const mine = findProgramAddress(seeds, program);
    const theirs = publisherPda(seeds, program);
    assert.equal(mine.address, encodeBase58(theirs.address));
    assert.equal(mine.bump, theirs.bump);
  }
});

test('keypairs sign verifiably and round-trip through the secret key', () => {
  const kp = Keypair.generate();
  const msg = Buffer.from('hello');
  const pub = createPublicKey({key: Buffer.concat([Buffer.from('302a300506032b6570032100', 'hex'), kp.publicKeyBytes]), format: 'der', type: 'spki'});
  assert.ok(verify(null, msg, pub, kp.sign(msg)));
  assert.equal(Keypair.fromSecretKey(kp.secretKey).publicKey, kp.publicKey);
  const bad = Buffer.from(kp.secretKey); bad[40] ^= 1;
  assert.throws(() => Keypair.fromSecretKey(bad), /does not match/);
});

test('legacy messages decode to the instructions they were compiled from, payer first', () => {
  const s = sample();
  const {message, signers} = compileLegacy(s.ixs, s.payer.publicKey, k());
  assert.equal(signers[0], s.payer.publicKey);
  assert.deepEqual(signers.sort(), [s.payer.publicKey, s.other.publicKey].sort());
  expectFlags(s.ixs, decodeMessage(message));
  const {wire} = signTransaction(compileLegacy(s.ixs, s.payer.publicKey, k()), [s.payer, s.other]);
  assert.equal(wire[0], 2, 'two signatures');
  assert.throws(() => signTransaction(compileLegacy(s.ixs, s.payer.publicKey, k()), [s.payer]), /missing signer/);
});

test('v0 messages load table keys (never signers or programs) and decode to the same instructions', () => {
  const s = sample();
  const tables = [{key: k(), addresses: [s.c, s.prog1, s.other.publicKey, s.a]}];
  const compiled = compileV0(s.ixs, s.payer.publicKey, k(), tables);
  assert.equal(compiled.message[0], 0x80);
  assert.equal(compiled.lookedUp, 2, 'a and c come from the table; the program and the signer stay static');
  expectFlags(s.ixs, decodeMessage(compiled.message, tables));
  assert.equal(compileV0(s.ixs, s.payer.publicKey, k(), []).lookedUp, 0);
});

test('compact-u16 encoding', () => {
  assert.deepEqual([...compactU16(0)], [0]);
  assert.deepEqual([...compactU16(127)], [127]);
  assert.deepEqual([...compactU16(128)], [0x80, 1]);
  assert.deepEqual([...compactU16(16384)], [0x80, 0x80, 1]);
});

test('the Devnet deployment reproduces the published accounts', () => {
  const ids = devnetDeployment();
  assert.equal(ids.launch, '6CT9jddYSUeKZd3Zf14girMe3Mh93qmwsdvkJTCMpwZb');
  assert.equal(dexVaultOf(ids), '7GntPPsGmk8hp8XvWbsy9YVCCC7g9TsboVqBocHUiFmF');
  assert.equal(associatedTokenAddress(ids.treasuryOwner, ids.quoteMint), 'DyTYKRu1b8CBhLYHXMaRg6kxbotfhaMhLrnY4AnPjdyn');
  assert.equal(curveFor(ids, 'JUPyiwrYJFskUPiHa7hkeR8VUtAeFoSYbKedZNsDvCN').curve, 'D25zETjpraMaiJ8LATidTUZAjek85j2ELhpNix8tnx3M');
  assert.equal(tableKeys(ids).length, 11);
});

test('instruction account counts match the programs\' dispatch', () => {
  const ids = devnetDeployment();
  const c = curveFor(ids, 'JUPyiwrYJFskUPiHa7hkeR8VUtAeFoSYbKedZNsDvCN');
  const m = migrationFor(ids, c);
  const w = k();
  const holder = {owner: w, shares: k(), quote: k()};
  assert.equal(build.open(ids, w, c).keys.length, 8);
  assert.equal(build.buy(ids, w, k(), k(), c, k(), 1n, 1n).keys.length, 9);
  assert.equal(build.sell(ids, w, k(), k(), c, k(), 1n, 1n).data.length, 18);
  assert.equal(build.reopen(ids, c).keys.length, 1);
  assert.equal(build.graduate(ids, w, c, m, {a: k(), b: k(), feed: k()}).keys.length, 27);
  assert.equal(build.claim(ids, holder, c, m, k(), 5n, 0n).keys.length, 20);
  const withLegs = build.claim(ids, holder, c, m, k(), 5n, 0n, k(), 1);
  assert.equal(withLegs.keys.length, 22);
  assert.equal(withLegs.data[17], 1, 'accept-zero flag');
  assert.equal(build.splitterCrank(ids, m, k(), 254).keys.length, 11);
});

test('curve accounts decode by the documented layout', () => {
  const d = Buffer.alloc(288);
  d.write('PUCURVE1', 0, 'latin1'); d[8] = 1; d[10] = 1;
  d.writeBigUInt64LE(500_000_000n, 128); d.writeBigUInt64LE(1_797_000_000n, 136);
  const s = decodeCurveAccount(d);
  assert.equal(s.phase, 'frozen'); assert.equal(s.reopened, true); assert.equal(s.reserve, 500_000_000n); assert.equal(s.market, null);
  assert.throws(() => decodeCurveAccount(Buffer.alloc(288)), /not a curve/);
});

test('argument parsing', () => {
  assert.deepEqual(parseArgs(['sell', 'MINT', 'all', '--send', '--min-quote', '5']), {command: 'sell', args: ['MINT', 'all'], opts: {send: true, 'min-quote': '5'}});
  assert.throws(() => parseArgs(['buy', '--keypair']), /needs a value/);
});

/** A fake RPC for sendAndConfirm: `statuses` (plain) and `history` (searchTransactionHistory) are consumed per read. */
function fakeRpc({statuses = [], history = [], finalizedHeight = 11, txFails = false, sendFails = null, statusFails = false} = {}) {
  const calls = {sent: [], heights: []};
  return {calls,
    getLatestBlockhash: async () => ({blockhash: Keypair.generate().publicKey, lastValidBlockHeight: 10}),
    sendRawTransaction: async wire => { calls.sent.push(wire); if (sendFails && calls.sent.length === 1) throw sendFails; return 'sig'; },
    getBlockHeight: async commitment => { calls.heights.push(commitment); return finalizedHeight; },
    getTransaction: async () => { if (txFails) throw new Error('timeout'); return {meta: {computeUnitsConsumed: 7}}; },
    getSignatureStatuses: async (_s, opts = {}) => {
      if (statusFails) throw new Error('503');
      return [(opts.searchTransactionHistory ? history : statuses).shift() ?? null];
    },
  };
}
const oneIx = () => ({programId: Keypair.generate().publicKey, keys: [], data: Buffer.alloc(0)});

test('sendAndConfirm decides only on confirmed or finalized statuses', async () => {
  const {sendAndConfirm} = await import('../lib/solana.mjs');
  const payer = Keypair.generate();
  const processedErrThenOk = fakeRpc({finalizedHeight: 5, statuses: [{confirmationStatus: 'processed', slot: 4, err: {InstructionError: [0, {Custom: 1}]}},
    {confirmationStatus: 'confirmed', slot: 5, err: null}]});
  const ok = await sendAndConfirm(processedErrThenOk, [oneIx()], payer, [], {pollMs: 1, recheckMs: 1});
  assert.equal(ok.slot, 5, 'a processed error is not terminal');
  const failed = fakeRpc({finalizedHeight: 5, statuses: [{confirmationStatus: 'confirmed', slot: 6, err: {InstructionError: [0, {Custom: 909}]}}]});
  await assert.rejects(sendAndConfirm(failed, [oneIx()], payer, [], {pollMs: 1}), e => e.code === 909 && e.final === true);
  const noDetails = fakeRpc({finalizedHeight: 5, txFails: true, statuses: [{confirmationStatus: 'finalized', slot: 7, err: null}]});
  const r = await sendAndConfirm(noDetails, [oneIx()], payer, [], {pollMs: 1});
  assert.equal(r.details, 'details unavailable', 'a failing getTransaction does not turn success into failure');
});

test('expiry needs the finalized height past last valid and two empty history reads; RPC errors give outcome unknown', async () => {
  const {sendAndConfirm} = await import('../lib/solana.mjs');
  const payer = Keypair.generate();
  const late = fakeRpc({history: [null, {confirmationStatus: 'processed', slot: 8}, {confirmationStatus: 'processed', slot: 8}], statuses: [null, null, {confirmationStatus: 'confirmed', slot: 9, err: null}]});
  const landed = await sendAndConfirm(late, [oneIx()], payer, [], {pollMs: 1, recheckMs: 1});
  assert.equal(landed.slot, 9, 'one empty read followed by a sighting keeps following the transaction');
  assert.ok(late.calls.heights.every(c => c === 'finalized'));
  assert.equal(new Set(late.calls.sent.map(w => w.toString('hex'))).size, 1, 'only the identical signed bytes are ever sent');
  const gone = fakeRpc({history: [null, null]});
  await assert.rejects(sendAndConfirm(gone, [oneIx()], payer, [], {pollMs: 1, recheckMs: 1}),
    e => e.expired === true && /explorer/.test(e.message) && e.message.includes(e.signature));
  const broken = fakeRpc({statusFails: true});
  await assert.rejects(sendAndConfirm(broken, [oneIx()], payer, [], {pollMs: 1}), e => e.outcomeUnknown === true && /outcome unknown, signature \w+/.test(e.message) && !e.expired);
  const lostSend = fakeRpc({sendFails: Object.assign(new Error('socket hang up'), {})});
  await assert.rejects(sendAndConfirm(lostSend, [oneIx()], payer, [], {pollMs: 1}), e => e.outcomeUnknown === true);
  const preflight = fakeRpc({sendFails: Object.assign(new Error('preflight'), {rpc: {code: -32002, data: {err: {InstructionError: [0, {Custom: 903}]}}}})});
  await assert.rejects(sendAndConfirm(preflight, [oneIx()], payer, [], {pollMs: 1}), e => e.code === 903 && !e.outcomeUnknown);
  const {exitCodeOf} = await import('../perpup.mjs');
  assert.equal(exitCodeOf({outcomeUnknown: true}), 3);
  assert.equal(exitCodeOf({expired: true}), 4);
  assert.equal(exitCodeOf(new Error('x')), 1);
});

test('a confirmed or finalized status found only in the history decides at once', async () => {
  const {sendAndConfirm} = await import('../lib/solana.mjs');
  const payer = Keypair.generate();
  // Recent reads return null (the status left the cache); the first history read is finalized.
  const ok = fakeRpc({history: [{confirmationStatus: 'finalized', slot: 12, err: null}]});
  assert.equal((await sendAndConfirm(ok, [oneIx()], payer, [], {pollMs: 1, recheckMs: 1})).slot, 12);
  const bad = fakeRpc({history: [{confirmationStatus: 'finalized', slot: 13, err: {InstructionError: [0, {Custom: 911}]}}]});
  await assert.rejects(sendAndConfirm(bad, [oneIx()], payer, [], {pollMs: 1, recheckMs: 1}), e => e.code === 911 && e.final === true && !e.outcomeUnknown);
  // Found only by the second history read, after one empty read.
  const second = fakeRpc({history: [null, {confirmationStatus: 'confirmed', slot: 14, err: null}]});
  assert.equal((await sendAndConfirm(second, [oneIx()], payer, [], {pollMs: 1, recheckMs: 1})).slot, 14);
  const secondBad = fakeRpc({history: [null, {confirmationStatus: 'confirmed', slot: 15, err: {InstructionError: [0, {Custom: 903}]}}]});
  await assert.rejects(sendAndConfirm(secondBad, [oneIx()], payer, [], {pollMs: 1, recheckMs: 1}), e => e.code === 903 && e.final === true);
});

test('a dry run sends no valid signature: placeholder zeros and sigVerify off', async () => {
  const {simulate, Connection: Conn} = await import('../lib/solana.mjs');
  const payer = Keypair.generate();
  const bodies = [];
  const conn = new Conn('http://rpc.invalid', {fetchImpl: async (_url, init) => {
    const body = JSON.parse(init.body);
    bodies.push(body);
    const result = body.method === 'getLatestBlockhash' ? {value: {blockhash: Keypair.generate().publicKey, lastValidBlockHeight: 1}}
      : {value: {err: null, logs: [], accounts: null}};
    return {ok: true, json: async () => ({jsonrpc: '2.0', id: body.id, result})};
  }});
  const ix = {programId: Keypair.generate().publicKey, keys: [{pubkey: payer.publicKey, isSigner: true, isWritable: true}], data: Buffer.from([1])};
  await simulate(conn, [ix], payer);
  const sim = bodies.find(b => b.method === 'simulateTransaction');
  assert.equal(sim.params[1].sigVerify, false);
  const wire = Buffer.from(sim.params[0], 'base64');
  assert.equal(wire[0], 1, 'one signature slot');
  assert.ok(wire.subarray(1, 65).equals(Buffer.alloc(64)), 'the signature slot is all zeros');
  assert.ok(!wire.includes(payer.sign(wire.subarray(65))), 'no valid signature anywhere in the wire');
});

test('key file errors never quote the file', async () => {
  const {writeFileSync, mkdtempSync} = await import('node:fs');
  const {join} = await import('node:path'); const {tmpdir} = await import('node:os');
  const dir = mkdtempSync(join(tmpdir(), 'client-key-'));
  const secretish = '[12,34,56,78,SECRETBYTES,90]';
  writeFileSync(join(dir, 'bad.json'), secretish);
  writeFileSync(join(dir, 'short.json'), '[1,2,3]');
  for (const f of ['bad.json', 'short.json']) {
    assert.throws(() => Keypair.fromFile(join(dir, f)), e => /not a readable Solana key file/.test(e.message) && !/SECRETBYTES|12,34|Unexpected|position/.test(e.message));
  }
});

test('portfolio discovery queries each leg slot by market and keeps only active legs', async () => {
  const {activeLegs, marketPortfolios, PORTFOLIO} = await import('../lib/exits.mjs');
  const ids = devnetDeployment();
  const market = k(); const other = k();
  const pfl = (legs) => {
    const d = Buffer.alloc(PORTFOLIO.size);
    legs.forEach(([slot, m, active, open = true]) => {
      const at = PORTFOLIO.legBase + slot * PORTFOLIO.legStride;
      d[at] = active ? 1 : 0;
      if (open) { d[at + 1] = 1; d.writeBigUInt64LE(5n, at + 48); }
      decodeBase58(m, 32).copy(d, at + 16);
    });
    return d;
  };
  const accounts = {A: pfl([[0, market, true]]), B: pfl([[0, other, true], [3, market, true]]), C: pfl([[2, market, false]]), D: pfl([[1, market, true, false]])};
  const queries = [];
  const conn = {getProgramAccounts: async (program, filters) => {
    queries.push({program, filters});
    const off = filters[2].memcmp.offset;
    return Object.entries(accounts).filter(([, d]) => encodeBase58(d.subarray(off, off + 32)) === filters[2].memcmp.bytes)
      .map(([pubkey, data]) => ({pubkey, account: {data}}));
  }};
  const found = await marketPortfolios(conn, ids, market);
  assert.deepEqual(found, [{address: 'A', open: true, otherMarkets: []}, {address: 'B', open: true, otherMarkets: [other]}, {address: 'D', open: false, otherMarkets: []}]);
  assert.equal(queries.length, 8);
  assert.deepEqual(queries[3].filters, [{dataSize: 976}, {memcmp: {offset: 24, bytes: ids.dex}}, {memcmp: {offset: 144 + 3 * 104 + 16, bytes: market}}]);
  assert.deepEqual(activeLegs(accounts.C), []);
});

test('the command line refuses unknown commands and claims without a minimum', async () => {
  const {main, COMMANDS} = await import('../perpup.mjs');
  assert.equal(await main([]), 2);
  assert.equal(await main(['no-such-command']), 2);
  const ids = devnetDeployment();
  const curve = Buffer.alloc(288); curve.write('PUCURVE1', 0, 'latin1'); curve[8] = 2;
  const kp = Keypair.generate();
  const {writeFileSync, mkdtempSync} = await import('node:fs');
  const {join} = await import('node:path'); const {tmpdir} = await import('node:os');
  const file = join(mkdtempSync(join(tmpdir(), 'client-test-')), 'id.json');
  writeFileSync(file, JSON.stringify([...kp.secretKey]));
  const cx = {ids, opts: {keypair: file}, conn: {getAccountInfo: async () => ({owner: ids.launch, data: curve})}};
  await assert.rejects(COMMANDS.claim(cx, ['JUPyiwrYJFskUPiHa7hkeR8VUtAeFoSYbKedZNsDvCN', 'all']), /--min-quote/);
  const none = {ids, opts: {keypair: file}, conn: {getAccountInfo: async () => null}};
  await assert.rejects(COMMANDS.sell(none, ['JUPyiwrYJFskUPiHa7hkeR8VUtAeFoSYbKedZNsDvCN', 'all']), /no curve exists/);
});

test('the Devnet deployment reads the lookup table and treasury account from the bring-up record', async () => {
  const {bringupRecord} = await import('../lib/perpup.mjs');
  const ids = devnetDeployment();
  const rec = bringupRecord();
  assert.equal(ids.globalTable, rec.accounts.lookupTable.address);
  assert.deepEqual(rec.accounts.lookupTable.keys, tableKeys(ids));
  assert.equal(ids.treasuryAccount, rec.accounts.treasuryUsdcAccount);
});

/** A fake chain for resolveMarketFlow: one market and portfolios whose legs change as steps run. */
function flowChain({status = 1, legs, claimCodes = {}, clearRemovesLeg = false}) {
  const ids = devnetDeployment();
  const market = Buffer.alloc(464); market[4] = status;
  const state = {status, legs: structuredClone(legs), sent: [], attempted: [], gone: new Set()};
  const encodePfl = l => {
    const d = Buffer.alloc(976);
    const at = 144;
    d[at] = 1; if (l.open) { d[at + 1] = 1; d.writeBigUInt64LE(5n, at + 48); }
    decodeBase58(l.market, 32).copy(d, at + 16);
    return d;
  };
  return {ids, state,
    conn: {
      getAccountInfo: async () => { market[4] = state.status; return {owner: ids.core, data: market}; },
      getSlot: async () => 10_000_000,
      getProgramAccounts: async (_p, filters) => filters[2].memcmp.offset !== 160 ? []
        : Object.entries(state.legs).map(([pubkey, l]) => ({pubkey, account: {data: encodePfl(l)}})),
    },
    step: async (label, instructions) => {
      // What is recorded and executed is read from the instruction itself (Core opcode and portfolio account), not from the label.
      assert.equal(instructions.length, 1);
      const [{data, keys, programId}] = instructions;
      assert.equal(programId, ids.core);
      const op = {14: 'StartWindDown', 13: 'ClearDeadLeg', 16: 'ResolveMarket', 17: 'ClaimResolved'}[data[0]];
      const who = op === 'ClearDeadLeg' || op === 'ClaimResolved' ? keys[2].pubkey : undefined;
      assert.equal(label, who ? `${op} ${who}` : op, 'the label names the instruction that is sent');
      // As in the command: a step is simulated first, and one the simulation refuses is never broadcast.
      state.attempted.push(label);
      const refusal = op === 'ClearDeadLeg' && !state.legs[who].open ? 121
        : op === 'ClaimResolved' && state.gone.has(who) ? 125
          : op === 'ClaimResolved' ? claimCodes[who] : undefined;
      if (refusal !== undefined) return {refused: refusal};
      state.sent.push(label);
      if (op === 'ClearDeadLeg') { state.legs[who].open = false; if (clearRemovesLeg) state.gone.add(who); }
      if (op === 'ResolveMarket') state.status = 2;
      return {slot: 1};
    },
  };
}

test('resolve-market clears only open legs, so a restart after a partial wind-down proceeds', async () => {
  const {resolveMarketFlow} = await import('../lib/exits.mjs');
  const {migrationFor, curveFor} = await import('../lib/perpup.mjs');
  const mint = 'JUPyiwrYJFskUPiHa7hkeR8VUtAeFoSYbKedZNsDvCN';
  const probe = flowChain({legs: {}});
  const m = migrationFor(probe.ids, curveFor(probe.ids, mint)).market;
  // First run stops after one ClearDeadLeg (a crash); the second run resumes from the chain state.
  const chain = flowChain({status: 1, legs: {P1: {market: m, open: true}, P2: {market: m, open: true}}});
  const args = {conn: chain.conn, ids: chain.ids, mint, caller: k(), step: chain.step, waitForSlot: async () => {}};
  await assert.rejects(resolveMarketFlow({...args, hooks: {afterClear: async () => { throw new Error('crash'); }}}), /crash/);
  const summary = await resolveMarketFlow(args);
  assert.deepEqual(summary.cleared, ['P2'], 'the leg cleared before the crash is flat now and is not sent again');
  assert.deepEqual(summary.flat, ['P1']);
  assert.ok(!chain.state.sent.slice(1).includes('ClearDeadLeg P1'));
  assert.equal(chain.state.status, 2);
});

test('resolve-market fails and lists every unexpected ClaimResolved refusal', async () => {
  const {resolveMarketFlow} = await import('../lib/exits.mjs');
  const {migrationFor, curveFor} = await import('../lib/perpup.mjs');
  const mint = 'JUPyiwrYJFskUPiHa7hkeR8VUtAeFoSYbKedZNsDvCN';
  const probe = flowChain({legs: {}});
  const m = migrationFor(probe.ids, curveFor(probe.ids, mint)).market;
  const chain = flowChain({status: 2, legs: {P1: {market: m, open: false}, P2: {market: m, open: false}, P3: {market: m, open: false}},
    claimCodes: {P1: 125, P2: 999, P3: 108}});
  await assert.rejects(resolveMarketFlow({conn: chain.conn, ids: chain.ids, mint, caller: k(), step: chain.step, waitForSlot: async () => {}}),
    e => /P2: 999/.test(e.message) && /P3: 108/.test(e.message) && !/P1/.test(e.message));
});

test('buy says the curve freezes on the first fill and stays open on a refill after a reopen', async () => {
  const {COMMANDS} = await import('../perpup.mjs');
  const {generation} = await import('../lib/perpup.mjs');
  // The refill of a reopened curve: reserve 494,739,611, gross 5,310,364 buys exactly the remaining 5,260,389.
  const reserve = 494_739_611n;
  const image = reopened => curveImage({reopened, reserve, vQuote: BigInt(generation.terms.launch.virtualQuote) + reserve, vShares: 500_000_000_000n});
  for (const [reopened, want, never] of [[false, /reaches the target: the curve freezes/, /leaves it open/], [true, /reaches the target; .*leaves it open: shares can be sold until it graduates or freezes again/, /the curve freezes/]]) {
    const t = await commandContext();
    t.accounts[curveFor(t.ids, MINT).curve] = {owner: t.ids.launch, data: image(reopened)};
    const out = (await printed(() => COMMANDS.buy(t.cx, [MINT, '5310364']))).join('\n');
    assert.match(out, /spend 5260389 \+ fee 49974/);
    assert.match(out, want);
    assert.doesNotMatch(out, never);
    const sent = decodeMessage(t.sims[0].wire.subarray(65));
    assert.equal(sent.at(-1).keys.length, 9, 'the plain 9-account Buy');
  }
  const t = await commandContext();
  t.accounts[curveFor(t.ids, MINT).curve] = {owner: t.ids.launch, data: image(false)};
  assert.doesNotMatch((await printed(() => COMMANDS.buy(t.cx, [MINT, '1000000']))).join('\n'), /target/);
});

test('a dust sale quotes no fee and a zero payout, and encodes a zero minimum', async () => {
  const {COMMANDS, TERMS} = await import('../perpup.mjs');
  const {generation} = await import('../lib/perpup.mjs');
  const {buyQuote} = await import('../../protocol/generations/curve-first-1/release/rehearse-lib.mjs');
  // launch_dust_sale_opt_in: buy 10 USDC on a fresh curve, then sell one share atom.
  const b = buyQuote({vQuote: BigInt(generation.terms.launch.virtualQuote), vShares: BigInt(generation.terms.launch.virtualShares), reserve: 0n}, 10_000_000n, TERMS);
  const setup = async opts => {
    const t = await commandContext({opts});
    const c = curveFor(t.ids, MINT);
    t.accounts[c.curve] = {owner: t.ids.launch, data: curveImage(b.after)};
    t.accounts[c.shares] = {owner: 'token', data: mintImage(b.shares)};
    return t;
  };
  const t = await setup({'accept-zero': true});
  const out = (await printed(() => COMMANDS.sell(t.cx, [MINT, '1']))).join('\n');
  assert.match(out, /1 shares pay 0 \(output 0, fee 0\)/);
  assert.doesNotMatch(out, /-1/);
  const sell = decodeMessage(t.sims[0].wire.subarray(65)).at(-1);
  assert.equal(sell.data[0], 3);
  assert.equal(sell.data.readBigUInt64LE(1), 1n);
  assert.equal(sell.data.readBigUInt64LE(9), 0n, 'the default minimum is the quoted payout, zero');
  assert.equal(sell.data[17], 1, 'accept-zero flag');
  const plain = await setup({});
  assert.match((await printed(() => COMMANDS.sell(plain.cx, [MINT, '1']))).join('\n'), /pays nothing.*--accept-zero/);
});

test('the resolve-market preview lists exactly the steps the run sends', async () => {
  const {COMMANDS} = await import('../perpup.mjs');
  const {resolveMarketFlow} = await import('../lib/exits.mjs');
  const probe = flowChain({legs: {}});
  const m = migrationFor(probe.ids, curveFor(probe.ids, MINT)).market;
  const cases = [
    // A wind-down interrupted after the first ClearDeadLeg: one open and one flat leg.
    {status: 1, legs: {P1: {market: m, open: false}, P2: {market: m, open: true}},
      steps: ['ClearDeadLeg P2', 'ResolveMarket', 'ClaimResolved P1', 'ClaimResolved P2']},
    // Already resolved: only the residual claim remains.
    {status: 2, legs: {P1: {market: m, open: false}}, steps: ['ClaimResolved P1']},
    // Still active and stale: the wind-down starts first.
    {status: 0, legs: {P1: {market: m, open: true}}, steps: ['StartWindDown', 'ClearDeadLeg P1', 'ResolveMarket', 'ClaimResolved P1']},
  ];
  for (const c of cases) {
    const preview = flowChain(c);
    const t = await commandContext();
    const lines = await printed(() => COMMANDS['resolve-market']({...t.cx, conn: preview.conn}, [MINT]));
    const listed = lines.filter(l => /^ {2}\d+\. /.test(l)).map(l => l.replace(/^ {2}\d+\. /, '').replace(/ \(attempted;.*$/, ''));
    assert.deepEqual(listed, c.steps, `preview for status ${c.status}`);
    assert.deepEqual(preview.state.sent, [], 'a preview sends nothing');
    const run = flowChain(c);
    await resolveMarketFlow({conn: run.conn, ids: run.ids, mint: MINT, caller: k(), step: run.step, waitForSlot: async () => {}});
    assert.deepEqual(run.state.sent, c.steps, `run for status ${c.status}`);
  }
  const out = (await printed(async () => {
    const t = await commandContext();
    await COMMANDS['resolve-market']({...t.cx, conn: flowChain(cases[0]).conn}, [MINT]);
  })).join('\n');
  assert.match(out, /1 open, 1 flat/);
  assert.doesNotMatch(out, /ClearDeadLeg P1/);
});

test('the wind-down plan stops before ClearDeadLeg for portfolios with legs in other markets, and before a fresh mark', async () => {
  const {windDownPlan} = await import('../lib/exits.mjs');
  const blocked = windDownPlan({status: 1, portfolios: [{address: 'P1', open: true, otherMarkets: ['X']}, {address: 'P2', open: true, otherMarkets: []}]});
  assert.deepEqual(blocked.steps, []);
  assert.match(blocked.blocked, /RefreshLeg.*P1/);
  assert.doesNotMatch(blocked.blocked, /P2/);
  const fresh = windDownPlan({status: 0, portfolios: [], now: 5n, staleAfterSlot: 9n});
  assert.deepEqual(fresh.steps, []);
  assert.match(fresh.blocked, /not stale yet.*after slot 9/);
  const both = windDownPlan({status: 0, portfolios: [{address: 'P1', open: true, otherMarkets: ['X']}], now: 5n, staleAfterSlot: 9n});
  assert.deepEqual(both.unsupported, ['P1'], 'counted before the mark is stale too');
  assert.match(both.blocked, /not stale yet/);
  const resolved = windDownPlan({status: 2, portfolios: [{address: 'P1', open: true, otherMarkets: ['X']}]});
  assert.deepEqual(resolved.steps, ['ClaimResolved P1'], 'after resolution nothing is cleared, so other legs do not matter');
});

test('buy and sell refuse a curve that is not open, and a buy on a curve already at the target', async () => {
  const {COMMANDS, TERMS} = await import('../perpup.mjs');
  const {generation} = await import('../lib/perpup.mjs');
  const at = async image => { const t = await commandContext(); t.accounts[curveFor(t.ids, MINT).curve] = {owner: t.ids.launch, data: curveImage(image)}; return t; };
  const full = {reserve: TERMS.target, vQuote: BigInt(generation.terms.launch.virtualQuote) + TERMS.target, vShares: 400_000_000_000n};
  // Right after a Reopen the reserve still equals the target: Launch refuses the buy with 900.
  const reopened = await at({...full, reopened: true});
  await assert.rejects(COMMANDS.buy(reopened.cx, [MINT, '1000000']), /already holds the target.*900/);
  assert.equal(reopened.sims.length, 0);
  for (const [phase, want] of [[1, /frozen.*900.*reopen/], [2, /graduated.*900.*claim/]]) {
    const t = await at({...full, phase, reopened: true});
    await assert.rejects(COMMANDS.buy(t.cx, [MINT, '1000000']), want);
    await assert.rejects(COMMANDS.sell(t.cx, [MINT, '5']), want);
    assert.equal(t.sims.length, 0);
  }
});

test('--help prints the usage block only', async () => {
  const {main} = await import('../perpup.mjs');
  const lines = []; const original = console.log; console.log = (...a) => lines.push(a.join(' '));
  try { await main(['--help']); } finally { console.log = original; }
  const text = lines.join('\n');
  assert.match(text, /resolve-market <mint>/);
  assert.match(text.trimEnd().split('\n').at(-1), /^\s+\S/, 'the last line belongs to the command list');
  assert.doesNotMatch(text, /Parses `argv`|Simulates, and with --send/);
});

test('a simulation returns the compute units it consumed, and a dry run prints them', async () => {
  const {simulate, Connection: Conn} = await import('../lib/solana.mjs');
  const {COMMANDS} = await import('../perpup.mjs');
  const payer = Keypair.generate();
  const rpc = value => new Conn('http://rpc.invalid', {fetchImpl: async (_url, init) => {
    const body = JSON.parse(init.body);
    const result = body.method === 'getLatestBlockhash' ? {value: {blockhash: Keypair.generate().publicKey, lastValidBlockHeight: 1}} : {context: {slot: 5}, value};
    return {ok: true, json: async () => ({jsonrpc: '2.0', id: body.id, result})};
  }});
  const ok = await simulate(rpc({err: null, logs: [], accounts: null, unitsConsumed: 94_555}), [oneIx()], payer);
  assert.equal(ok.unitsConsumed, 94_555);
  const failed = await simulate(rpc({err: {InstructionError: [0, {Custom: 903}]}, logs: [], accounts: null, unitsConsumed: 1_234}), [oneIx()], payer);
  assert.deepEqual([failed.code, failed.unitsConsumed], [903, 1_234]);
  assert.equal((await simulate(rpc({err: null, logs: [], accounts: null}), [oneIx()], payer)).unitsConsumed, null, 'an endpoint that reports none');

  const t = await commandContext({simulation: {err: null, logs: [], accounts: null, unitsConsumed: 4_321}});
  assert.match((await printed(() => COMMANDS.reopen(t.cx, [MINT]))).join('\n'), /reopen: simulation ok, 4321 compute units \(not sent/);
  const refused = await commandContext({simulation: {err: {InstructionError: [0, {Custom: 909}]}, logs: [], accounts: null, unitsConsumed: 777}});
  assert.match((await printed(() => COMMANDS.reopen(refused.cx, [MINT]))).join('\n'), /simulation refused with 909 after 777 compute units/);
  const silent = await commandContext();
  assert.match((await printed(() => COMMANDS.reopen(silent.cx, [MINT]))).join('\n'), /reopen: simulation ok \(not sent/);
});

test('a simulation succeeds only on an explicit err null, with every account that was asked for', async () => {
  const {simulate, Connection: Conn} = await import('../lib/solana.mjs');
  const payer = Keypair.generate();
  const rpc = value => new Conn('http://rpc.invalid', {fetchImpl: async (_url, init) => {
    const body = JSON.parse(init.body);
    const result = body.method === 'getLatestBlockhash' ? {value: {blockhash: Keypair.generate().publicKey, lastValidBlockHeight: 1}} : {context: {slot: 5}, ...value};
    return {ok: true, json: async () => ({jsonrpc: '2.0', id: body.id, result})};
  }});
  const addresses = [payer.publicKey, Keypair.generate().publicKey];
  for (const [value, asked] of [[{}, {}], [{value: {logs: []}}, {}], [{value: {err: null, accounts: null}}, {addresses}],
    [{value: {err: null, accounts: [null]}}, {addresses}]]) {
    await assert.rejects(simulate(rpc(value), [oneIx()], payer, [], asked), /simulateTransaction: incomplete answer/);
  }
  assert.equal((await simulate(rpc({value: {err: null, accounts: [null, null]}}), [oneIx()], payer, [], {addresses})).code, null);
  // Accounts that only a preview shows do not stop the run; a missing err still does.
  const preview = {addresses, preview: true};
  assert.equal((await simulate(rpc({value: {err: null, accounts: null}}), [oneIx()], payer, [], preview)).code, null);
  await assert.rejects(simulate(rpc({value: {accounts: null}}), [oneIx()], payer, [], preview), /incomplete answer/);
  // A refused simulation returns no accounts; its code is what counts.
  assert.equal((await simulate(rpc({value: {err: {InstructionError: [0, {Custom: 7}]}, accounts: null}}), [oneIx()], payer, [], {addresses})).code, 7);
});

test('the preview says which steps are attempts: ClaimResolved is not sent for a leg ClearDeadLeg removed', async () => {
  const {COMMANDS} = await import('../perpup.mjs');
  const {resolveMarketFlow} = await import('../lib/exits.mjs');
  const probe = flowChain({legs: {}});
  const m = migrationFor(probe.ids, curveFor(probe.ids, MINT)).market;
  // A leg without residual PnL is freed by ClearDeadLeg; its ClaimResolved then answers Core 125 in simulation.
  const c = {status: 1, legs: {P1: {market: m, open: true}}, clearRemovesLeg: true};
  const run = flowChain(c);
  const summary = await resolveMarketFlow({conn: run.conn, ids: run.ids, mint: MINT, caller: k(), step: run.step, waitForSlot: async () => {}});
  assert.deepEqual(run.state.attempted, ['ClearDeadLeg P1', 'ResolveMarket', 'ClaimResolved P1']);
  assert.deepEqual(run.state.sent, ['ClearDeadLeg P1', 'ResolveMarket'], 'two broadcasts for three planned steps');
  assert.equal(summary.claimResolved.P1, 'already settled (125), final');
  const t = await commandContext();
  const out = (await printed(() => COMMANDS['resolve-market']({...t.cx, conn: flowChain(c).conn}, [MINT]))).join('\n');
  assert.match(out, /3\. ClaimResolved P1 \(attempted; not sent if the leg is already gone, Core 125\)/);
  assert.match(out, /each step is simulated first and sent only if the simulation accepts it/);
});

test('sell refuses an amount of zero shares before quoting', async () => {
  const {COMMANDS} = await import('../perpup.mjs');
  const {generation} = await import('../lib/perpup.mjs');
  const t = await commandContext();
  const c = curveFor(t.ids, MINT);
  t.accounts[c.curve] = {owner: t.ids.launch, data: curveImage({reserve: 5n, vQuote: BigInt(generation.terms.launch.virtualQuote) + 5n, vShares: 400_000_000_000n})};
  t.accounts[c.shares] = {owner: 'token', data: mintImage(9n)};
  // `all` with an empty share account: Launch refuses zero shares with 902; --accept-zero does not apply.
  await assert.rejects(COMMANDS.sell(t.cx, [MINT, 'all']), /no shares to sell/);
  await assert.rejects(COMMANDS.sell(t.cx, [MINT, '0']), /no shares to sell/);
  assert.equal(t.sims.length, 0);
});

test('resolve-market --send simulates every step and broadcasts only those the simulation accepts', async () => {
  const {COMMANDS} = await import('../perpup.mjs');
  const probe = flowChain({legs: {}});
  const m = migrationFor(probe.ids, curveFor(probe.ids, MINT)).market;
  const pfl = k();
  const chain = flowChain({status: 1, legs: {[pfl]: {market: m, open: true}}});
  const t = await commandContext({opts: {send: true}});
  // The command's own step function runs against this endpoint: ClearDeadLeg frees the leg, so ClaimResolved answers 125.
  const simulated = []; const broadcast = [];
  const opOf = wire => decodeMessage(wire.subarray(65)).at(-1).data[0];
  let cleared = false;
  const conn = {...chain.conn,
    getLatestBlockhash: t.cx.conn.getLatestBlockhash,
    simulate: async wire => { simulated.push(opOf(wire)); return {err: opOf(wire) === 17 && cleared ? {InstructionError: [0, {Custom: 125}]} : null, logs: [], accounts: null}; },
    sendRawTransaction: async wire => {
      const op = opOf(wire); broadcast.push(op);
      if (op === 13) { cleared = true; delete chain.state.legs[pfl]; }
      if (op === 16) chain.state.status = 2;
      return 'sig';
    },
    getBlockHeight: async () => 5,
    getSignatureStatuses: async () => [{confirmationStatus: 'confirmed', slot: 6, err: null}],
    getTransaction: async () => ({meta: {computeUnitsConsumed: 1}}),
  };
  // The portfolio list is read before ClearDeadLeg, so the portfolio stays in the plan after its leg is gone.
  const out = (await printed(() => COMMANDS['resolve-market']({...t.cx, conn}, [MINT]))).join('\n');
  assert.deepEqual(simulated, [13, 16, 17], 'ClearDeadLeg, ResolveMarket, ClaimResolved are simulated');
  assert.deepEqual(broadcast, [13, 16], 'the refused ClaimResolved is not broadcast');
  assert.ok(out.includes(`ClaimResolved ${pfl}: refused 125`));
  assert.match(out, /already settled \(125\), final/);
});

test('a claim dry run whose node shows no post-state goes on without the preview', async () => {
  const {COMMANDS} = await import('../perpup.mjs');
  const t = await commandContext({simulation: {err: null, logs: [], accounts: null}});
  const c = curveFor(t.ids, MINT);
  const m = migrationFor(t.ids, c);
  t.accounts[c.curve] = {owner: t.ids.launch, data: curveImage({phase: 2})};
  t.accounts[m.portfolio] = {owner: t.ids.core, data: portfolioImage()};
  t.cx.opts['min-quote'] = '0';
  // The node's answer passes through the client's own reading of it.
  const node = new Connection('http://rpc.invalid', {fetchImpl: async (_url, init) => ({ok: true, json: async () => ({jsonrpc: '2.0',
    id: JSON.parse(init.body).id, result: {context: {slot: 1}, value: {err: null, logs: [], accounts: null}}})})});
  t.cx.conn.simulate = (wire, options) => node.simulate(wire, options);
  t.cx.ids = {...t.ids, globalTable: undefined};
  const out = await printed(() => COMMANDS.claim(t.cx, [MINT, '5']));
  assert.match(out.join('\n'), /claim: simulation ok/);
});
