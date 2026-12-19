// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * The ABI dependency catalog states what PerpUp assumes about upstream. These tests bind it to the PerpUp sources
 * that make the assumptions (Launch.lean, the rehearsal and client modules), so the catalog cannot drift from the code
 * it describes: change a constant there and this test fails until the catalog follows.
 */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {describe, it} from 'node:test';
import {extractFileFacts, normalizeValue} from './lib/lean-abi.mjs';
import {MKT, MKT_STATUS, DEX, PFL, PV, PVR, CORE_ERR, POS_SCALE} from '../../protocol/generations/curve-first-1/release/rehearse-market.mjs';
import {DEX_SIZE} from '../../protocol/generations/curve-first-1/release/rehearse-lib.mjs';
import {PORTFOLIO, activeLegs} from '../../client/lib/exits.mjs';
import {explainRefusal} from '../../client/lib/claim.mjs';

const entries = JSON.parse(readFileSync(new URL('./abi-catalog.json', import.meta.url), 'utf8')).entries;
const byId = new Map(entries.map(e => [e.id, e]));
const entry = id => { const e = byId.get(id); assert.ok(e, `catalog entry ${id}`); return e; };
const offsetOf = e => Number(/@(\d+)$/.exec(e.expected)?.[1]);
const numeric = e => normalizeValue(String(e.expected));

describe('catalog shape', () => {
  it('has unique ids, known kinds, a key with a module prefix and at least one consumer each', () => {
    assert.equal(new Set(entries.map(e => e.id)).size, entries.length);
    for (const e of entries) {
      assert.ok(['value', 'opcode', 'closure', 'wire'].includes(e.kind), e.id);
      assert.match(e.key, /^(layout|core|adapter|matcher|vault):/, e.id);
      assert.ok(Array.isArray(e.usedBy) && e.usedBy.length > 0, `${e.id} names no consumer`);
      if (!['closure', 'wire'].includes(e.kind)) assert.ok(e.expected !== null && e.expected !== undefined, `${e.id} states no expected value`);
    }
  });
  it('every consumer file it names exists in the repository', () => {
    for (const e of entries) for (const u of e.usedBy) {
      const file = /^[\w./-]+\.(?:lean|mjs|md)/.exec(u)?.[0];
      if (file) assert.doesNotThrow(() => readFileSync(new URL(`../../${file}`, import.meta.url)), `${e.id}: ${file}`);
    }
  });
});

describe('catalog against Launch.lean', () => {
  const launch = extractFileFacts('launch', readFileSync(new URL('../../protocol/generations/curve-first-1/sources/launch/Launch.lean', import.meta.url), 'utf8'));
  const constant = name => { const v = [...launch].find(([k]) => k === `launch:${name}` || k.endsWith(`.${name}`))?.[1]; assert.ok(v, `Launch.lean constant ${name}`); return v.split('=')[1]; };
  const bound = {SIZE_MARKET: 'size.Market', SIZE_PORTFOLIO: 'portfolio.size', SIZE_ADAPTER: 'adapter.size', SIZE_MATCHER: 'matcherContext.size', SIZE_VAULT: 'vault.size',
    SIZE_RECEIPT: 'receipt.size', RECEIPT_SHARES: 'receipt.shares', RECEIPT_PENDING: 'receipt.pendingWithdrawShares', VAULT_TOTAL_PENDING: 'vault.totalPendingShares',
    MAGIC_MARKET: 'magic.market', POS_SCALE: 'scale.position', UPSTREAM_MAX_PRICE: 'limit.maxPrice', UPSTREAM_MAX_OI: 'limit.maxOi', FEED_PYTH_V2: 'adapter.feedPythV2',
    PYTH_DISC: 'adapter.discPythV2', TAG_ORACLE: 'tag.oracleAuth', TAG_VAULT_AUTH: 'tag.vaultAuth'};
  for (const [name, id] of Object.entries(bound)) {
    it(`${name} equals the catalog value of ${id}`, () => assert.equal(constant(name), numeric(entry(id))));
  }
  it('MARKET_REWARD_RECIPIENT equals the offset of Market.rewardRecipient', () => assert.equal(constant('MARKET_REWARD_RECIPIENT'), `n:${offsetOf(entry('Market.rewardRecipient'))}`));
});

describe('catalog against the rehearsal and client modules', () => {
  it('the leg side enum the exit client classifies by', () => {
    assert.equal(numeric(entry('side.FLAT')), 'n:0');
    const leg = Buffer.alloc(PORTFOLIO.size);
    const at = PORTFOLIO.legBase;
    leg[at] = 1; leg.writeBigUInt64LE(5n, at + 48);
    leg[at + 1] = Number(numeric(entry('side.FLAT')).slice(2));
    assert.equal(activeLegs(leg)[0].open, false);
    leg[at + 1] = Number(numeric(entry('side.LONG')).slice(2));
    assert.equal(activeLegs(leg)[0].open, true);
  });
  it('Market offsets, statuses and the position scale', () => {
    for (const name of ['status', 'markPrice', 'lastOracleSlot', 'windDownSlot', 'insurance', 'oiLong', 'oiShort', 'rewardAccrued', 'rewardRecipient', 'buffer']) {
      assert.equal(MKT[name], offsetOf(entry(`Market.${name}`)), `MKT.${name}`);
    }
    assert.deepEqual([MKT_STATUS.active, MKT_STATUS.windDown], [0, 1]);
    assert.equal(numeric(entry('status.ACTIVE')), 'n:0');
    assert.equal(numeric(entry('status.WINDDOWN')), 'n:1');
    assert.equal(numeric(entry('status.RESOLVED')), `n:${MKT_STATUS.resolved}`);
    assert.equal(numeric(entry('scale.position')), `n:${POS_SCALE}`);
  });
  it('DEX offsets and size', () => {
    for (const name of ['vaultBalance', 'totalCapital', 'totalInsurance', 'totalResidual', 'totalRewards', 'totalBuffer']) assert.equal(DEX[name], offsetOf(entry(`Dex.${name}`)), `DEX.${name}`);
    assert.equal(numeric(entry('size.Dex')), `n:${DEX_SIZE}`);
  });
  it('portfolio, vault and receipt layout', () => {
    assert.equal(numeric(entry('portfolio.size')), `n:${PFL.size}`);
    assert.equal(PFL.lockedMm, offsetOf(entry('PortfolioHeader.totalLockedMm')));
    assert.equal(PFL.freeCapital, offsetOf(entry('PortfolioHeader.capital')));
    assert.equal(numeric(entry('vault.totalShares')), `n:${PV.totalShares}`);
    assert.equal(numeric(entry('vault.totalPendingShares')), `n:${PV.totalPending}`);
    assert.equal(numeric(entry('receipt.shares')), `n:${PVR.shares}`);
    assert.equal(PORTFOLIO.size, 976);
    assert.equal(PORTFOLIO.dex, offsetOf(entry('PortfolioHeader.dex')));
    assert.equal(PORTFOLIO.legStride, Number(numeric(entry('size.Leg')).slice(2)));
    assert.equal(PORTFOLIO.legBase, Number(numeric(entry('size.PortfolioHeader')).slice(2)));
    assert.equal(PORTFOLIO.legMarket, offsetOf(entry('Leg.market')));
  });
  it('the Core errors the rehearsal asserts', () => {
    assert.equal(numeric(entry('error.oracleNotStale')), `n:${CORE_ERR.oracleNotStale}`);
    assert.equal(numeric(entry('error.insufficientFunds')), `n:${CORE_ERR.insufficientFunds}`);
    assert.equal(numeric(entry('error.legNotFound')), `n:${CORE_ERR.legNotFound}`);
  });
});

describe('catalog against the client refusal codes', () => {
  it('every custom error code the claim client explains has a catalog entry with that value', () => {
    const catalogued = new Set(entries.filter(e => e.id.startsWith('error.')).map(e => Number(numeric(e).slice(2))));
    const explained = Array.from({length: 600}, (_, i) => i).filter(code => explainRefusal(code) !== null);
    assert.ok(explained.length >= 9, `found ${explained.length} explained refusal codes`);
    for (const code of explained) assert.ok(catalogued.has(code), `refusal code ${code} is not in the catalog`);
  });
});

describe('catalog covers every wire contract of a called handler', () => {
  it('each opcode entry has a closure and a wire entry for the same handler', () => {
    for (const e of entries.filter(x => x.kind === 'opcode')) {
      const [module] = e.key.split(':');
      const name = e.expected.split('.').pop();
      assert.ok(byId.has(`wire.${module}.${name}`), `wire entry for ${e.id}`);
      assert.ok(byId.has(`closure.${module}.${name}`), `closure entry for ${e.id}`);
    }
  });
});

describe('catalog covers every instruction the rehearsal builds', () => {
  it('each Core, Adapter and Vault opcode byte used by rehearse-market.mjs and Launch.lean has an opcode entry', () => {
    const source = readFileSync(new URL('../../protocol/generations/curve-first-1/release/rehearse-market.mjs', import.meta.url), 'utf8');
    const coreOps = [...source.matchAll(/programId: p\.core, data: (?:Buffer\.concat\(\[)?Buffer\.from\(\[(\d+)/g)].map(m => Number(m[1]));
    assert.ok(coreOps.length >= 8, `found ${coreOps.length} Core opcodes in rehearse-market.mjs`);
    for (const op of new Set(coreOps)) assert.ok(byId.has(`opcode.core.${op}`), `Core opcode ${op}`);
    for (const id of ['opcode.adapter.1', 'opcode.adapter.0', 'opcode.vault.0', 'opcode.vault.1', 'opcode.vault.2', 'opcode.vault.3', 'opcode.matcher.0', 'opcode.core.2', 'opcode.core.21']) assert.ok(byId.has(id), id);
  });
});
