// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import {describe, it} from 'node:test';
import {diffFacts, dispatchArms, evaluateCatalog, extractFacts, moduleOf, normalizeValue, stripComments, usedByPerpUp} from './lean-abi.mjs';

const LAYOUT = `
/-! doc -/
namespace Percolator
def POS_SCALE : UInt64 := 1_000_000 -- scale
def MAGIC_MARKET : UInt32 := 0x50544B4D
/- nested /- comment -/ def HIDDEN : UInt64 := 1 -/
namespace PErr
  def legNotFound : UInt64 := 125
end PErr
svm_struct Market where
  magic  : u32 @ 0
  status : u8  @ 4

  rewardRecipient : pubkey @ 312
namespace IxOp
  def initDex : UInt8 := 0
  def trade   : UInt8 := 23
end IxOp
theorem sizes : Market.size = 464 ∧ Dex.size = 136 := by decide
end Percolator
`;
const CORE = `
namespace Percolator.Core
def handleA (input : Ptr) : SolanaM Unit := do
  foo
  bar

def dispatch (input : Ptr) : SolanaM Unit := do
  let op ← loadU8 ix.ptr 0
  if op == IxOp.initDex then
    SimpleOps.handleA input
  else if op == IxOp.trade then SimpleOps.handleB input
  else if op == 7 then handleC input
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) := 1
end Percolator.Core
`;
const files = {'Percolator/Layout.lean': LAYOUT, 'Percolator/Core/Dispatch.lean': CORE, 'Percolator/Verify/Skipped.lean': 'def X : Nat := 1'};

describe('moduleOf', () => {
  it('maps the ABI surface and ignores everything else', () => {
    assert.equal(moduleOf('Percolator/Layout.lean'), 'layout');
    assert.equal(moduleOf('Percolator/Core/SimpleOps.lean'), 'core');
    assert.equal(moduleOf('Percolator/PercolatorVault.lean'), 'vault');
    assert.equal(moduleOf('Percolator/Verify/Foo.lean'), null);
    assert.equal(moduleOf('Percolator/Core/notes.md'), null);
  });
});

describe('stripComments and normalizeValue', () => {
  it('removes nested block and line comments and keeps the line count', () => {
    const out = stripComments('a /- x /- y -/ z -/ b -- c\nd');
    assert.equal(out.split('\n').length, 2);
    assert.ok(!/[xyzc]/.test(out.replace(/[ab d\n]/g, '')));
  });
  it('normalises numeric literals and leaves expressions as text', () => {
    assert.equal(normalizeValue('1_000'), 'n:1000');
    assert.equal(normalizeValue('0x10'), 'n:16');
    assert.equal(normalizeValue('a  +  b'), 'a + b');
  });
});

describe('extractFacts', () => {
  const facts = extractFacts(files);
  it('reads namespaced constants, struct fields and sizes, and ignores commented-out definitions', () => {
    assert.equal(facts.get('layout:Percolator.POS_SCALE'), 'UInt64=n:1000000');
    assert.equal(facts.get('layout:Percolator.MAGIC_MARKET'), 'UInt32=n:1347701581');
    assert.equal(facts.get('layout:Percolator.PErr.legNotFound'), 'UInt64=n:125');
    assert.equal(facts.get('layout:struct.Market.rewardRecipient'), 'pubkey@312');
    assert.equal(facts.get('layout:struct.Market.status'), 'u8@4');
    assert.equal(facts.get('layout:size.Market'), 'n:464');
    assert.equal(facts.get('layout:size.Dex'), 'n:136');
    assert.equal(facts.has('layout:Percolator.HIDDEN'), false);
    assert.equal([...facts.keys()].some(k => k.includes('Skipped') || k.includes(':X')), false);
  });
  it('maps opcodes to handlers, resolving IxOp names and keeping literal opcodes', () => {
    assert.equal(facts.get('core:opcode.0'), 'SimpleOps.handleA');
    assert.equal(facts.get('core:opcode.23'), 'SimpleOps.handleB');
    assert.equal(facts.get('core:opcode.7'), 'handleC');
    assert.equal(facts.get('core:dispatch.IxOp.trade'), 'SimpleOps.handleB');
  });
  it('fingerprints handlers by their normalised text', () => {
    const a = extractFacts(files).get('core:handler.handleA');
    assert.match(a, /^[0-9a-f]{64}$/);
    const reformatted = extractFacts({...files, 'Percolator/Core/Dispatch.lean': CORE.replace('  foo\n  bar', '    foo   -- note\n\n    bar')});
    assert.equal(reformatted.get('core:handler.handleA'), a);
    const edited = extractFacts({...files, 'Percolator/Core/Dispatch.lean': CORE.replace('bar', 'baz')});
    assert.notEqual(edited.get('core:handler.handleA'), a);
  });
  it('lists dispatch arms of a chain', () => {
    assert.deepEqual(dispatchArms(CORE).map(a => a.op), ['IxOp.initDex', 'IxOp.trade', '7']);
  });
});

describe('diffFacts', () => {
  it('reports added, removed and changed keys, sorted', () => {
    const d = diffFacts(new Map([['a', '1'], ['b', '2'], ['c', '3']]), new Map([['a', '1'], ['b', '9'], ['d', '4']]));
    assert.deepEqual(d.map(x => [x.key, x.change]), [['b', 'changed'], ['c', 'removed'], ['d', 'added']]);
  });
});

describe('usedByPerpUp', () => {
  it('finds upstream names that PerpUp Lean sources mention, qualified or as UPPER_CASE constants, not in comments', () => {
    const facts = extractFacts(files);
    const used = usedByPerpUp(facts, {'x.lean': 'def f := PErr.legNotFound + Percolator.POS_SCALE + MAGIC_MARKET -- IxOp.trade'});
    assert.deepEqual(Object.keys(used).sort(), ['layout:Percolator.MAGIC_MARKET', 'layout:Percolator.PErr.legNotFound', 'layout:Percolator.POS_SCALE']);
  });
});

describe('evaluateCatalog', () => {
  const before = extractFacts(files);
  const catalog = [
    {id: 'pos', key: 'layout:Percolator.POS_SCALE', kind: 'value', expected: '1000000', usedBy: ['Launch']},
    {id: 'rr', key: 'layout:struct.Market.rewardRecipient', kind: 'value', expected: 'pubkey@312', usedBy: ['Launch']},
    {id: 'op', key: 'core:opcode.23', kind: 'opcode', expected: 'SimpleOps.handleB', usedBy: ['rehearsal']},
    {id: 'h', key: 'core:closure.handleA', kind: 'closure', expected: null, usedBy: ['rehearsal']},
    {id: 'w', key: 'core:wire.handleA', kind: 'wire', expected: null, usedBy: ['rehearsal']},
  ];
  it('is clean when nothing changed', () => {
    const r = evaluateCatalog(catalog, before, before);
    assert.deepEqual([r.breaking.length, r.review.length, r.catalogErrors.length, r.touched.length], [0, 0, 0, 0]);
  });
  it('fails a changed constant, a moved struct field and a re-routed opcode', () => {
    const after = extractFacts({...files, 'Percolator/Layout.lean': LAYOUT.replace('1_000_000', '2_000_000').replace('rewardRecipient : pubkey @ 312', 'rewardRecipient : pubkey @ 320'),
      'Percolator/Core/Dispatch.lean': CORE.replace('IxOp.trade then SimpleOps.handleB', 'IxOp.trade then SimpleOps.handleZ')});
    const r = evaluateCatalog(catalog, before, after);
    assert.deepEqual(r.breaking.map(b => b.id).sort(), ['op', 'pos', 'rr']);
  });
  it('fails a removed item', () => {
    const after = extractFacts({...files, 'Percolator/Layout.lean': LAYOUT.replace('def POS_SCALE : UInt64 := 1_000_000 -- scale\n', '')});
    const r = evaluateCatalog(catalog, before, after);
    assert.equal(r.breaking.find(b => b.id === 'pos').why, 'removed upstream');
  });
  it('reports a changed called handler as review, not breaking, when its wire contract is the same', () => {
    const after = extractFacts({...files, 'Percolator/Core/Dispatch.lean': CORE.replace('bar', 'baz')});
    const r = evaluateCatalog(catalog, before, after);
    assert.deepEqual([r.breaking.length, r.review.map(x => x.id)], [0, ['h']]);
  });
  it('fails a changed wire contract of a called handler', () => {
    const after = extractFacts({...files, 'Percolator/Core/Dispatch.lean': CORE.replace('  foo\n  bar', '  let a ← loadU64 ix.ptr 9\n  foo')});
    const r = evaluateCatalog(catalog, before, after);
    assert.deepEqual(r.breaking.map(x => x.id), ['w']);
  });
  it('a change in a helper reached from the handler changes its closure but not its own text', () => {
    const helper = `${CORE.replace('  foo\n  bar', '  helper x')}\ndef helper (x : Nat) := 1\n`;
    const base = extractFacts({...files, 'Percolator/Core/Dispatch.lean': helper});
    const changed = extractFacts({...files, 'Percolator/Core/Dispatch.lean': helper.replace('def helper (x : Nat) := 1', 'def helper (x : Nat) := 2')});
    assert.equal(base.get('core:handler.handleA'), changed.get('core:handler.handleA'));
    assert.notEqual(base.get('core:closure.handleA'), changed.get('core:closure.handleA'));
  });
  it('reports an entry that does not hold at the baseline as a catalog error and still compares', () => {
    const r = evaluateCatalog([{...catalog[0], expected: '999'}], before, before);
    assert.equal(r.catalogErrors.length, 1);
    assert.equal(r.catalogErrors[0].atBaseline, 'UInt64=n:1000000');
  });
  it('a key missing at both pins is a catalog error, never a silent pass', () => {
    const r = evaluateCatalog([{id: 'ghost', key: 'layout:Percolator.NOPE', kind: 'value', expected: '1', usedBy: []}], before, before);
    assert.equal(r.catalogErrors.length, 1);
  });
  it('treats an auto-detected use as breaking when its value changes', () => {
    const after = extractFacts({...files, 'Percolator/Layout.lean': LAYOUT.replace('125', '126')});
    const used = usedByPerpUp(before, {'x.lean': 'PErr.legNotFound'});
    const r = evaluateCatalog([], before, after, used);
    assert.equal(r.breaking.length, 1);
    assert.equal(r.breaking[0].key, 'layout:Percolator.PErr.legNotFound');
  });
});
