// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// A node whose answers are short, lack an account or contradict each other: nothing is left out of the holdings
// without a word, and an empty listing is told as what this node listed.
import assert from 'node:assert/strict';
import {mkdtempSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {test} from 'node:test';
import {nodeOf, run} from './exit-cli.mjs';
import {CONFIG, PORTFOLIO, SITE, address, coin, connection, portfolio} from './exit-fixtures.mjs';
import {holdings} from './holdings.mjs';

const WALLET = address(40);
const INCOMPLETE = /says nothing about what the wallet holds/;

/** The coin with one portfolio that is listed, behind a node that `change` can break. */
function listed(change = () => {}) {
  const accounts = coin(WALLET);
  const fake = connection(accounts);
  fake.getProgramAccounts = async program => (program === SITE.core && accounts.has(PORTFOLIO)
    ? [{pubkey: PORTFOLIO, account: portfolio(WALLET)}] : []);
  change(fake, accounts);
  return {fake, accounts};
}

const shortened = (fake, of = PORTFOLIO) => {
  const read = fake.getMultipleAccounts;
  fake.getMultipleAccounts = async keys => (keys.includes(of) ? {value: []} : read(keys));
};

test('a short read is an error, not a wallet without holdings', async () => {
  const {fake} = listed(fake => shortened(fake));
  await assert.rejects(holdings(SITE, nodeOf(fake), WALLET), INCOMPLETE);
});

test('a listed account that a follow-up read does not give is an error, not a skipped holding', async () => {
  const {fake} = listed((fake, accounts) => {
    const read = fake.getMultipleAccounts;
    fake.getMultipleAccounts = async keys => ({value: (await read(keys)).value.map((found, i) => (keys[i] === PORTFOLIO ? null : found))});
  });
  await assert.rejects(holdings(SITE, nodeOf(fake), WALLET), INCOMPLETE);
});

test('an account that was closed between two reads is read again, and that is said', async () => {
  const {fake} = listed((fake, accounts) => {
    const list = fake.getProgramAccounts;
    let closed = false;
    fake.getProgramAccounts = async program => {
      const found = await list(program);
      if (found.length && !closed) { closed = true; accounts.delete(PORTFOLIO); }
      return found;
    };
  });
  const notes = [];
  assert.deepEqual(await holdings(SITE, nodeOf(fake, {note: text => notes.push(text)}), WALLET), []);
  assert.equal(notes.length, 1);
  assert.match(notes[0], /read again/);
});

test('a position whose market the node does not give is an error', async () => {
  const account = portfolio(WALLET);
  account.data.writeUInt8(1, 136);
  account.data.writeUInt8(1, 137);
  Buffer.alloc(32, 50).copy(account.data, 152);
  const {fake} = listed((fake, accounts) => {
    accounts.set(PORTFOLIO, account);
    fake.getProgramAccounts = async program => (program === SITE.core ? [{pubkey: PORTFOLIO, account}] : []);
  });
  await assert.rejects(holdings(SITE, nodeOf(fake), WALLET), /did not give the market .*says nothing about what the wallet holds/);
});

test('a listing that is not what was asked for is an error', async () => {
  for (const account of [{owner: SITE.core, data: Buffer.alloc(3)}, {...portfolio(WALLET), owner: address(9)}, portfolio(address(41))]) {
    const {fake} = listed(fake => { fake.getProgramAccounts = async program => (program === SITE.core ? [{pubkey: PORTFOLIO, account}] : []); });
    await assert.rejects(holdings(SITE, nodeOf(fake), WALLET), INCOMPLETE);
  }
});

test('status prints JSON, and says once on stderr whose list it is, by the host and nothing more of its address', async t => {
  const dir = mkdtempSync(join(tmpdir(), 'reads-'));
  t.after(() => rmSync(dir, {recursive: true, force: true}));
  writeFileSync(join(dir, 'site.json'), JSON.stringify(CONFIG));
  for (const [change, rows] of [[(fake, accounts) => accounts.delete(PORTFOLIO), 0], [() => {}, 1]]) {
    const {fake} = listed(change);
    const printed = [];
    const notes = [];
    const code = await run(['status', '--wallet', WALLET, '--config', join(dir, 'site.json'), '--rpc', 'https://node.example:8899/v2/KEY?api-key=SECRET'],
      {connectionOf: () => fake, print: line => printed.push(line), note: line => notes.push(line)});
    assert.equal(code, 0);
    assert.equal(printed.length, 1);
    assert.equal(JSON.parse(printed[0]).length, rows);
    assert.equal(notes.length, 1);
    assert.match(notes[0], /^as listed by node\.example:8899; a node can leave accounts out/);
    assert.doesNotMatch(notes[0], /KEY|SECRET/);
  }
});
