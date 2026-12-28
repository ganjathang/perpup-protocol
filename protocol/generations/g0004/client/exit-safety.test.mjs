// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Sending: a signed packet is on disk before it leaves, is followed by its signature after a crash and never signed
// again while it is undecided; one process holds the journal, and it serves one cluster, signer and deployment.
import assert from 'node:assert/strict';
import {existsSync, mkdtempSync, readFileSync, readdirSync, rmSync, statSync, writeFileSync, writeSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {test} from 'node:test';
import {Keypair} from '../../../../client/lib/solana.mjs';
import {run} from './exit-cli.mjs';
import {CONFIG, PORTFOLIO, SITE, address, coin, connection} from './exit-fixtures.mjs';
import {withJournal} from './sending.mjs';

const LANDED = {confirmationStatus: 'finalized', err: null};
const lost = () => { throw new Error('socket hang up'); };

function workspace(t) {
  const dir = mkdtempSync(join(tmpdir(), 'exit-send-'));
  t.after(() => rmSync(dir, {recursive: true, force: true}));
  const signer = Keypair.generate();
  const key = (name, pair) => writeFileSync(join(dir, name), JSON.stringify([...pair.secretKey]), {mode: 0o600});
  key('key.json', signer);
  key('other.json', Keypair.generate());
  writeFileSync(join(dir, 'site.json'), JSON.stringify(CONFIG));
  return {dir, signer, accounts: coin(signer.publicKey), journal: join(dir, 'journal')};
}

/** `check` is a second node, `amount` the figure of another command, `command` words in place of a withdrawal. */
async function send(work, node, {key = 'key.json', named = true, again, amount, command, check, print} = {}) {
  const printed = [];
  const argv = [...(command ?? ['withdraw', '--send', '--portfolio', PORTFOLIO]), '--keypair', join(work.dir, key), '--rpc', 'http://node',
    '--config', join(work.dir, 'site.json'), ...(named ? ['--journal', work.journal] : []), ...(again ? ['--again', again] : []),
    ...(amount ? ['--amount', amount] : []), ...(check ? ['--check-rpc', 'http://second'] : [])];
  const code = await run(argv, {connectionOf: url => (url === 'http://second' ? check : node),
    print: line => { print?.(line); printed.push(JSON.parse(line)); }, pollMs: 0, polls: 3});
  return {code, printed};
}

const lines = work => readFileSync(work.journal, 'utf8').trim().split('\n').map(line => JSON.parse(line));
const packets = work => lines(work).filter(line => line.kind === 'packet');

test('the packet is on disk before it is sent, and the summary is shown before', async t => {
  const work = workspace(t);
  let onDisk = null;
  const node = connection(work.accounts, {submit: () => { onDisk = packets(work); }, status: () => LANDED});
  const {code, printed} = await send(work, node);
  assert.equal(code, 0);
  assert.equal(onDisk[0].wire, node.calls.sent[0].toString('base64'));
  assert.equal(lines(work).at(-1).status, 'landed');
  assert.deepEqual(printed[0].summary[0], {does: 'allows compute units', units: 1_400_000});
  const {usdcBaseUnits, from} = printed[0].summary.at(-1);
  assert.deepEqual([usdcBaseUnits, from], ['7', PORTFOLIO]);
  assert.equal(printed[0].feeLamports, '5000');
  assert.equal(statSync(work.journal).mode & 0o777, 0o600);
});

test('the journal is named for the cluster, the signer and the deployment', async t => {
  const work = workspace(t);
  await send(work, connection(work.accounts, {status: () => LANDED}), {named: false});
  const [name] = readdirSync(work.dir).filter(file => file.endsWith('.journal'));
  for (const part of [address(70), work.signer.publicKey, SITE.register]) assert.ok(name.includes(part.slice(0, 8)), name);
});

test('after a lost answer the next start follows the same signature and signs nothing', async t => {
  const work = workspace(t);
  const first = connection(work.accounts, {submit: lost});
  assert.equal((await send(work, first)).code, 3);
  const [{signature}] = packets(work);

  const undecided = connection(work.accounts);
  assert.equal((await send(work, undecided)).code, 3);
  assert.equal(undecided.calls.blockhash, 0);
  assert.ok(undecided.calls.sent.every(wire => wire.equals(first.calls.sent[0])), 'only the same bytes again');

  const found = connection(work.accounts, {status: asked => (asked === signature ? LANDED : null)});
  // It is told first, and the command of this run is that very one: refused.
  await assert.rejects(send(work, found), new RegExp(`${signature}.*--again`));
  assert.equal(found.calls.blockhash, 0);
});

test('an identical command after one that landed is refused unless --again', async t => {
  const work = workspace(t);
  const node = () => connection(work.accounts, {status: () => LANDED});
  // The answer is lost on the way out: nothing was read, and the retry must not pay a second time.
  const broken = line => { if (JSON.parse(line).outcome) throw new Error('EPIPE'); };
  await assert.rejects(send(work, node(), {print: broken}), /EPIPE/);
  const [{signature}] = packets(work);
  const retry = node();
  await assert.rejects(send(work, retry), new RegExp(`${signature} landed.*--again ${signature}`, 's'));
  assert.equal(retry.calls.blockhash, 0);
  assert.equal((await send(work, node(), {amount: '3'})).code, 0);
  assert.equal((await send(work, node(), {again: signature})).code, 0);
  assert.equal(packets(work).length, 3);
});

test('a repeated --again line does not pay a third time', async t => {
  // The deliberate repeat ends without its answer in both ways: the output is lost, or the chain has not decided yet.
  for (const [ends, how] of [[{print: line => { if (JSON.parse(line).outcome) throw new Error('EPIPE'); }}, {status: () => LANDED}],
    [{}, {submit: lost}]]) {
    const work = workspace(t);
    await send(work, connection(work.accounts, {status: () => LANDED}));
    const [{signature: first}] = packets(work);
    const repeat = send(work, connection(work.accounts, how), {again: first, ...ends});
    if (ends.print) await assert.rejects(repeat, /EPIPE/);
    else assert.equal((await repeat).code, 3);

    const retry = connection(work.accounts, {status: () => LANDED});
    const [, {signature: second}] = packets(work);
    await assert.rejects(send(work, retry, {again: first}), new RegExp(`${second} landed.*--again ${second}`, 's'));
    assert.deepEqual([packets(work).length, retry.calls.blockhash], [2, 0]);
  }
});

test('--again names a landing of the identical command, or nothing is sent', async t => {
  const work = workspace(t);
  const node = connection(work.accounts, {status: () => LANDED});
  await assert.rejects(send(work, node, {again: address(1)}), /nothing of this command has landed/);
  assert.equal(node.calls.blockhash, 0);
});

test('a signature that is not found is never ended by the tool, only by abandon', async t => {
  const work = workspace(t);
  await send(work, connection(work.accounts, {submit: lost}));
  const [{signature}] = packets(work);
  const gone = () => connection(work.accounts, {height: 11});
  const abandon = (node, check) => send(work, node, {command: ['abandon', signature], check});

  const {code, printed} = await send(work, gone());
  assert.deepEqual([code, printed.at(-1).outcome], [3, 'pending']);
  assert.match(printed.at(-1).note, new RegExp(`--check-rpc.*abandon ${signature}`, 's'));
  assert.ok(!lines(work).some(line => line.kind === 'status'), 'still undecided');

  for (const node of [connection(work.accounts, {height: 10}), connection(work.accounts, {height: 11, seen: 99})]) {
    await assert.rejects(abandon(node), /not abandoned/);
  }
  await assert.rejects(abandon(gone(), connection(work.accounts, {genesis: address(71)})), /another cluster/);
  await assert.rejects(send(work, gone(), {command: ['abandon', 'nothing']}), /no undecided transaction nothing/);

  const given = await abandon(gone(), connection(work.accounts));
  assert.deepEqual([given.code, given.printed[0].outcome], [0, 'abandoned']);
  assert.equal((await send(work, connection(work.accounts, {status: asked => (asked === signature ? null : LANDED)}))).code, 0);
});

test('a second node that finds the signature decides it, also against abandon', async t => {
  const work = workspace(t);
  await send(work, connection(work.accounts, {submit: lost}));
  const [{signature}] = packets(work);
  const {code, printed} = await send(work, connection(work.accounts, {height: 11}),
    {command: ['abandon', signature], check: connection(work.accounts, {status: () => LANDED})});
  assert.deepEqual([code, printed[0].outcome, lines(work).at(-1).status], [0, 'landed', 'landed']);
});

test('a packet is followed only for its cluster and its signer', async t => {
  const work = workspace(t);
  await send(work, connection(work.accounts, {submit: lost}));
  const before = readFileSync(work.journal, 'utf8');
  for (const [node, options, why] of [[connection(work.accounts, {genesis: address(71), height: 11}), {}, /genesis/],
    [connection(work.accounts, {height: 11}), {key: 'other.json'}, /signer/]]) {
    await assert.rejects(send(work, node, options), why);
    assert.equal(node.calls.sent.length, 0);
  }
  assert.equal(readFileSync(work.journal, 'utf8'), before);
});

test('one process holds the journal; a lock left behind is named and never taken over', async t => {
  const work = workspace(t);
  let second;
  const held = connection(work.accounts, {status: () => LANDED, submit: async () => {
    second = connection(work.accounts);
    await assert.rejects(send(work, second), new RegExp(`lock .*journal\\.lock, process ${process.pid}, \\d+ s old`));
  }});
  assert.equal((await send(work, held)).code, 0);
  assert.equal(second.calls.sent.length, 0);
  assert.ok(!existsSync(`${work.journal}.lock`), 'removed by its owner');

  writeFileSync(`${work.journal}.lock`, '999999999 dead\n');
  await assert.rejects(send(work, connection(work.accounts)), /process 999999999.*remove that file by hand/);
  assert.equal(readFileSync(`${work.journal}.lock`, 'utf8'), '999999999 dead\n');
});

test('a lock that is no longer this one is left', async t => {
  const work = workspace(t);
  const identity = {genesis: 'g', signer: 's', register: 'r'};
  await withJournal(work.journal, identity, async () => writeFileSync(`${work.journal}.lock`, '1 another\n'));
  assert.equal(readFileSync(`${work.journal}.lock`, 'utf8'), '1 another\n');
});

/** A disk that takes `room` more bytes, a few at a time. */
const disk = room => (fd, bytes, offset, length) => {
  const taken = Math.min(length, 7, room);
  room -= taken;
  return taken ? writeSync(fd, bytes, offset, taken) : 0;
};
const identity = {genesis: 'g', signer: 's', register: 'r'};
const packet = {command: 'withdraw', signature: 'abc', wire: 'AAAA', lastValidBlockHeight: 10};

test('a line is written whole, however little the disk takes at once, or not at all', async t => {
  const work = workspace(t);
  await withJournal(work.journal, identity, async journal => journal.packet(packet), {write: disk(1_000)});
  assert.equal(packets(work)[0].signature, 'abc');

  const before = readFileSync(work.journal, 'utf8');
  await assert.rejects(withJournal(work.journal, identity, async journal => journal.packet({...packet, signature: 'def'}), {write: disk(20)}),
    /disk full/);
  assert.equal(readFileSync(work.journal, 'utf8'), before);
});

test('an unfinished last line was never sent and is cut; a file of another kind is not touched', async t => {
  const work = workspace(t);
  await withJournal(work.journal, identity, async journal => journal.packet(packet));
  const whole = readFileSync(work.journal, 'utf8');
  writeFileSync(work.journal, `${whole}{"kind":"packet","sig`);
  await withJournal(work.journal, identity, async journal => assert.equal(journal.unresolved().length, 1));
  assert.equal(readFileSync(work.journal, 'utf8'), whole);

  for (const foreign of [readFileSync(join(work.dir, 'key.json'), 'utf8'), `${JSON.stringify(CONFIG)}\n`]) {
    writeFileSync(work.journal, foreign);
    await assert.rejects(withJournal(work.journal, identity, async () => {}), /not a journal/);
    assert.equal(readFileSync(work.journal, 'utf8'), foreign);
  }
});

test('a journal that cannot take the outcome tells the signature', async t => {
  const work = workspace(t);
  const node = connection(work.accounts, {status: () => LANDED});
  await assert.rejects(withJournal(work.journal, identity, async journal => {
    const full = {...journal, status: () => { throw new Error('ENOSPC'); }};
    const {sendJournaled} = await import('./sending.mjs');
    const signer = Keypair.fromFile(join(work.dir, 'key.json'));
    await sendJournaled(node, full, [], signer, {command: 'withdraw', pollMs: 0, polls: 1});
  }), new RegExp('the transaction \\w+ landed, but the journal .* could not be written \\(ENOSPC\\)'));
  assert.equal(packets(work).length, 1);
});

test('an option that the command does not use is refused before the node is asked', async t => {
  const work = workspace(t);
  const asked = () => { throw new Error('the node was asked'); };
  const refuses = (command, option, why) => assert.rejects(run([command, option, '1', '--keypair', join(work.dir, 'key.json'), '--rpc', 'http://node',
    '--config', join(work.dir, 'site.json')], {connectionOf: () => new Proxy({}, {get: () => asked})}), why);
  await refuses('request-redeem', '--amount', /does not take --amount.*--shares/);
  await refuses('redeem', '--amount', /--shares/);
  await refuses('request-deposit', '--shares', /--amount/);
  await refuses('withdraw', '--min', /does not take --min/);
  await refuses('status', '--nonce', /does not take --nonce/);
  await refuses('status', '--check-rpc', /does not take --check-rpc/);
});
