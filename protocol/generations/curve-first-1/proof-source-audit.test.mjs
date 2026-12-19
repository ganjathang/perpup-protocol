// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import test from 'node:test';
import assert from 'node:assert/strict';
import {findings} from './proof-source-audit.mjs';

const bad = {
  sorry: 'theorem x : 1 = 1 := sorry',
  sorryAx: 'theorem x : 1 = 2 := sorryAx _ false',
  admit: 'theorem x : 1 = 1 := by admit',
  native_decide: 'theorem x : 2 = 2 := by native_decide',
  axiom: 'axiom bad : False',
  inlineAxiom: 'namespace N axiom bad : False end N',
  stringDashes: 'def s := "--" theorem x : 1 = 2 := sorry',
  stringComment: 'def s := "/-" theorem x : 1 = 2 := sorry def t := "-/"',
  unsafe: 'unsafe def u : Nat := 1',
  implementedBy: '@[implemented_by g] def f : Nat := 1',
  extern: '@[extern "c_f"] def f (n : Nat) : Nat := n',
  opaque: 'opaque o : Nat',
  skipKernel: 'set_option debug.skipKernelTC true in theorem x : 1 = 1 := rfl',
  existsArrow: 'theorem y : ∃ n, n = 1 → True := ⟨0, fun _ => trivial⟩',
  ExistsArrow: 'theorem y : Exists (fun n : Nat => n = 1 → True) := ⟨0, fun _ => trivial⟩',
};

for (const [name, text] of Object.entries(bad)) {
  test(`refuses ${name}`, () => assert.ok(findings('a', text).length >= 1, text));
}

test('ignores the words in comments, strings and identifiers', () => {
  assert.deepEqual(findings('a', '-- no sorry here\n/- nor `native_decide`\n /- nested sorry -/ -/\ntheorem x : 1 = 1 := rfl'), []);
  assert.deepEqual(findings('a', 'def m := "sorry axiom"\ndef sorryAxLike := 1\ndef isExtern := 2'), []);
  assert.deepEqual(findings('a', 'theorem z : (∃ n, n = 1) ∧ True := ⟨⟨1, rfl⟩, trivial⟩'), []);
});
