-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.HandlerReads
import LeanSVM.Verify.DslEvent
import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.TypedRecord
import Percolator.Matchers.Proofs.Declared
import PerpUpG0004.Matcher.Program
import MatcherQuote

/-! # What an accepted call of the program does -/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.HandlerContract Percolator Percolator.Declared
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)
open LeanSVM.Verify.DslPubkeyQuery

namespace PerpUpG0004.Matcher

svm_record_theorems Context

end PerpUpG0004.Matcher

namespace PerpUpG0004.Matcher.Proofs

theorem table : entry = CheckedDispatch.dispatchRows rows PErr.invalidInstruction := rfl
theorem unique : (rows.map Prod.fst).Nodup := by decide

theorem quoteEntry_eq :
    quoteEntry = Handler.entry (fun _ => quoteHandler) getClockSlot PErr.aliasedAccounts :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

theorem quote_row : ((2 : UInt8), CheckedDispatch.exactly 3
    (Handler.entry (fun _ => quoteHandler) getClockSlot PErr.aliasedAccounts)) ∈ rows := by
  rw [← quoteEntry_eq]
  exact List.Mem.tail _ (List.Mem.head _)

theorem quote_safe : quoteHandler.toUpdateN.Safe := by
  refine quoteHandler.safe (tSpecs := fun _ => contextSpec)
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne)
    (fun _ => List.Mem.head _) (fun _ => rfl) (fun _ => rfl)
    (fun x a slot b long sat apart read computed _ => ?_)
  change Contract.Fits 232 (Context.set _).words
  exact Context.set_fits _ _ (Nat.le_refl _)

/-! ### The read stays inside the accounts -/

/-- What the read takes from the request. -/
def askOf (ix : ByteArray) : Policy.Ask :=
  ⟨byteArrayReadU64 ix 16 &&& 0xFF, (byteArrayReadU64 ix 16 >>> 8) &&& 0xFF, (byteArrayReadU64 ix 16 >>> 16) &&& 0xFF,
    byteArrayReadU64 ix 32, byteArrayReadU64 ix 40, byteArrayReadU64 ix 48, byteArrayReadU64 ix 56⟩

/-- The settings as the account holds them. -/
def settingsOf (data : ByteArray) : Policy.Pool :=
  let c := Context.readBytes data
  ⟨0, c.depth, c.halfSpread, c.skew, c.slope, c.maxOi, c.baseCapacity⟩

/-- The pool's money as the portfolio `data` holds it: capital plus locked margin, at most the largest 64-bit number. -/
def moneyOf (data : ByteArray) : UInt64 :=
  let capital := byteArrayReadU64 data Rec.Portfolio.capitalOff.toNat
  let locked := byteArrayReadU64 data Rec.Portfolio.totalLockedMmOff.toNat
  if capital.toNat + locked.toNat < 2 ^ 64 then capital + locked else 0xFFFFFFFFFFFFFFFF

/-- The pool as the rule sees it. -/
def poolOf (context portfolio : ByteArray) : Policy.Pool :=
  { settingsOf context with money := moneyOf portfolio }

theorem quote_read (x : Inputs (Fin 3)) (v : Seen) (read : quoteHandler.read.eval x = .ok v) :
    v.number = byteArrayReadU64 x.ix 8 ∧ v.ask = askOf x.ix ∧
      v.pool = poolOf (x.acct 0).data (x.acct 1).data := by
  unfold quoteHandler at read
  dsimp only at read
  query_ok [Query.arg, Context.q.marketId, Context.q.depth, Context.q.halfSpread, Context.q.skew, Context.q.slope,
    Context.q.maxOi, Context.q.baseCapacity] at read
  obtain ⟨_, _, _, _, _, money, sum, rfl⟩ := read
  change (Scalar.satAdd _ _).eval = _ at sum
  rw [Scalar.eval_satAdd] at sum
  exact ⟨rfl, rfl, congrArg (fun m => { settingsOf (x.acct 0).data with money := m }) (Except.ok.inj sum).symm⟩

theorem quote_bounded : quoteHandler.toUpdateN.Bounded := by
  refine quoteHandler.bounded (fun p listed => ?_) (fun x long sat _ => ?_)
  · simp only [quoteHandler, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ 232 by decide⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩
  · have size : UInt64.ofNat (x.acct 0).data.size = 232 :=
      (sat _ (List.Mem.head _)).exactSize 232 rfl
    have maker : (904 : UInt64) ≤ UInt64.ofNat (x.acct 1).data.size :=
      (sat _ (List.Mem.tail _ (List.Mem.head _))).minSize (by decide)
    have word : ∀ o : UInt64, o.toNat + 8 ≤ 904 → Fits x 1 o 8 := by
      intro o le
      have := UInt64.le_iff_toNat_le.mp maker
      have big : (904 : UInt64).toNat = 904 := by decide
      show AccountRegion.fits _ _ _
      unfold AccountRegion.fits
      omega
    have key : Fits x 0 144 32 := by
      show AccountRegion.fits _ _ _
      rw [size]
      unfold AccountRegion.fits
      decide
    unfold quoteHandler
    dsimp only
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x ⟨trivial, key⟩ fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x (Context.fits_q.marketId size (by decide)) fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x (word _ (by decide)) fun _ _ => ?_
    refine bind_bounded _ _ x (word _ (by decide)) fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x (Context.fits_q.depth size (by decide)) fun _ _ => ?_
    refine bind_bounded _ _ x (Context.fits_q.halfSpread size (by decide)) fun _ _ => ?_
    refine bind_bounded _ _ x (Context.fits_q.skew size (by decide)) fun _ _ => ?_
    refine bind_bounded _ _ x (Context.fits_q.slope size (by decide)) fun _ _ => ?_
    refine bind_bounded _ _ x (Context.fits_q.maxOi size (by decide)) fun _ _ => ?_
    exact bind_bounded _ _ x (Context.fits_q.baseCapacity size (by decide)) fun _ _ => trivial

/-! ### An accepted quote -/

theorem quote_computed (v : Seen) (slot : UInt64) (r : Quoted)
    (h : (quoteHandler.compute v slot).eval = .ok r) :
    ∃ a, (Policy.quote v.pool v.ask).eval = .ok a ∧ r = ⟨v.number, a.price, a.qty⟩ := by
  change (Policy.quote v.pool v.ask >>= fun a =>
    (Pure.pure ⟨v.number, a.price, a.qty⟩ : Scalar Quoted)).eval = .ok r at h
  obtain ⟨a, q, p⟩ := Scalar.eval_ok_bind.mp h
  exact ⟨a, q, (Scalar.eval_ok_pure.mp p).symm⟩

/-! ### The caller is no input

`Handler.decision` is what the program's checks and calculation make of the accounts and data that it was given: an error,
or the answer. `quote_runs_as_decided` says that a run, once its accounts are parsed, ends with just that. -/

theorem guarded (x : Inputs (Fin 3)) (v : Seen) (read : quoteHandler.toUpdateN.read.eval x = .ok v) :
    quoteHandler.read.eval x = .ok v := by
  change (guardedRead _ _ _ _).eval x = .ok v at read
  unfold guardedRead at read
  simp only [Query.query_bind, Query.exists_unit] at read
  exact read.2.2

/-- The price and the quantity, or the error. -/
def answered (x : Inputs (Fin 3)) (slot : UInt64) : Except UInt64 (UInt64 × UInt64) :=
  (quoteHandler.decision x slot).map fun found => (found.2.price, found.2.qty)

theorem quote_runs_as_decided : quoteHandler.IgnoresBehind := quoteHandler.behind_ignored quote_bounded

/-- The request has the form of Core's, and the accounts are the pool's: the program's checks before the rule pass. -/
def Taken (x : Inputs (Fin 3)) : Prop := ∃ v, quoteHandler.toUpdateN.read.eval x = .ok v

theorem taken_long {x : Inputs (Fin 3)} (taken : Taken x) : 64 ≤ x.ix.size := by
  obtain ⟨v, read⟩ := taken
  have read := (guarded x v read)
  unfold quoteHandler at read
  dsimp only at read
  query_ok [Query.arg] at read
  have size := congrArg UInt64.toNat read.1
  rw [UInt64.toNat_ofNat'] at size
  have : (quoteLen : UInt64).toNat = 64 := by decide
  have := Nat.mod_le x.ix.size (2 ^ 64)
  omega

/-- **The answer is the rule's**, of the row, the pool's money and the settings: price and quantity, or its error. -/
theorem answer_is_the_rule (x : Inputs (Fin 3)) (slot : UInt64) (taken : Taken x) :
    answered x slot = (Policy.quote (poolOf (x.acct 0).data (x.acct 1).data) (askOf x.ix)).eval.map
      fun a => (a.price, a.qty) := by
  have long := taken_long taken
  obtain ⟨v, read⟩ := taken
  obtain ⟨_, asked, pool⟩ := quote_read x v (guarded x v read)
  have short : ¬ x.ix.size < (64 : UInt64).toNat := Nat.not_lt.mpr long
  unfold answered Handler.decision
  rw [ite_eq_right short, read, ← asked, ← pool]
  change ((do let new ← (Policy.quote v.pool v.ask >>= fun a =>
    (Pure.pure ⟨v.number, a.price, a.qty⟩ : Scalar Quoted)).eval; return (v, new) : Except _ _).map _) = _
  rw [Scalar.eval_bind]
  cases (Policy.quote v.pool v.ask).eval <;> rfl

/-- **The answer or the error depends only on the row, the pool's money and the settings.** Two requests that are taken
and agree in these get the same, whoever sends them, in whatever transaction, at whatever slot, under whatever number and
with whatever else in the accounts. -/
theorem answer_depends_only_on_row_money_settings (x y : Inputs (Fin 3)) (slot slot' : UInt64) (hx : Taken x)
    (hy : Taken y) (row : askOf x.ix = askOf y.ix) (settings : settingsOf (x.acct 0).data = settingsOf (y.acct 0).data)
    (money : moneyOf (x.acct 1).data = moneyOf (y.acct 1).data) : answered x slot = answered y slot' := by
  rw [answer_is_the_rule x slot hx, answer_is_the_rule y slot' hy, row]
  unfold poolOf
  rw [settings, money]

/-- **The caller is no input**, for every refusal too, also those before the rule: with the same request to the same two
accounts of the pool the program decides the same, whoever signs, whatever stands in the third account and behind it, and
at any slot. -/
theorem caller_is_no_input (x y : Inputs (Fin 3)) (slot slot' : UInt64) (request : x.ix = y.ix) (program : x.pid = y.pid)
    (context : x.acct 0 = y.acct 0) (writable : x.writable 0 = y.writable 0) (portfolio : x.key 1 = y.key 1)
    (maker : x.acct 1 = y.acct 1) : quoteHandler.decision x slot = quoteHandler.decision y slot' := by
  let seen (z : Inputs (Fin 3)) : Inputs (Fin 3) :=
    { key := fun _ => z.key 1, acct := fun i => if i = 0 then z.acct 0 else z.acct 1, writable := fun _ => z.writable 0,
      signer := fun _ => false, ix := z.ix, pid := z.pid }
  have only (z : Inputs (Fin 3)) (t : UInt64) : quoteHandler.decision z t = quoteHandler.decision (seen z) 0 := rfl
  have same : seen x = seen y := by
    simp only [seen, request, program, context, writable, portfolio, maker]
  rw [only x, only y, same]

/-- What an accepted quote did, for all the theorems below: the answer of the rule stands in the first 32 bytes of the
context, nothing else changed, and no program was called. -/
theorem quote_accepted (d : Attempt PerpUpG0004.Matcher.entry 2 3) (ok : d.ok) :
    ∃ a, (Policy.quote (poolOf (d.c.acctOrEmpty (d.key 0)).data (d.c.acctOrEmpty (d.key 1)).data) (askOf d.ix)).eval =
        .ok a ∧
      (d.account 0 (R := ByteArray) id).new.data = applyWordsBytes (d.c.acctOrEmpty (d.key 0)).data
        (Context.set [.header 0, .seq (byteArrayReadU64 d.ix 8), .price a.price, .qty a.qty]).words ∧
      (d.account 0 (R := ByteArray) id).OnlyDataChanges ∧ d.OnlyChanges [d.key 0] ∧ d.calls = [] ∧
      (d.c.acctOrEmpty (d.key 0)).data.size = 232 := by
  have met := d.met (fun _ => quoteHandler) table quote_row quote_safe quote_bounded ok (by decide) unique
  obtain ⟨_, _, specs, v, new, read, computed⟩ := met
  obtain ⟨number, asked, pool⟩ := quote_read _ v read
  have ran := d.row table quote_row ok unique
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (by decide)
  obtain ⟨_, v', new', _, -, read', computed', -, silent, wrote⟩ :=
    Handler.ran_quiet (fun _ => quoteHandler) quote_safe quote_bounded (fun _ _ _ _ => rfl) d.fits ran (by decide)
  have vv : v' = v := Except.ok.inj (read'.symm.trans read)
  subst vv
  have nn : new' = new := Except.ok.inj (computed'.symm.trans computed)
  subst nn
  obtain ⟨a, quoted, rfl⟩ := quote_computed _ _ _ computed
  have listed : (d.key 0, (quoteHandler.fields 0 v' d.c.slot ⟨v'.number, a.price, a.qty⟩).words) ∈
      List.ofFn fun i : Fin 1 => (d.key (quoteHandler.targets i),
        (quoteHandler.fields i v' d.c.slot ⟨v'.number, a.price, a.qty⟩).words) :=
    List.mem_ofFn.mpr ⟨0, rfl⟩
  have record : (d.c.acctOrEmpty (d.key 0)).lamports ≠ 0 ∧ (d.c.acctOrEmpty (d.key 0)).data.size = 232 := by
    have sat := specs _ (List.Mem.head _)
    have held := (d.sat_record 0 contextSpec rfl rfl rfl rfl (UInt64.le_refl _)).mp sat
    exact ⟨held.2.2.1, held.2.2.2.2.1⟩
  have data := d.newData ok wrote listed (List.not_mem_nil) record.1 (R := ByteArray) id
  have only := d.onlyData ok wrote listed (List.not_mem_nil) record.1 (R := ByteArray) id
  have others : d.OnlyChanges [d.key 0] := by
    refine d.onlyChanges wrote (fun p member => ?_) (fun _ m => nomatch m)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact List.mem_singleton.mpr rfl
  have pool' : v'.pool = poolOf (d.c.acctOrEmpty (d.key 0)).data (d.c.acctOrEmpty (d.key 1)).data := pool
  have asked' : v'.ask = askOf d.ix := asked
  have number' : v'.number = byteArrayReadU64 d.ix 8 := number
  rw [pool', asked'] at quoted
  refine ⟨a, quoted, ?_, only, others, silent, record.2⟩
  have bytes := (congrArg ChainAcct.data data).trans (afterWrites_data _ _)
  rw [← number']
  exact bytes

/-! ### `Init` -/

theorem initEntry_eq :
    initEntry = Handler.entry (fun _ => initHandler) getClockSlot PErr.aliasedAccounts :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

theorem init_row : ((0 : UInt8), CheckedDispatch.exactly 1
    (Handler.entry (fun _ => initHandler) getClockSlot PErr.aliasedAccounts)) ∈ rows := by
  rw [← initEntry_eq]
  exact List.Mem.head _

theorem init_safe : initHandler.toUpdateN.Safe := by
  refine initHandler.safe (tSpecs := fun _ => freshSpec)
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne)
    (fun _ => List.Mem.head _) (fun _ => rfl) (fun _ => rfl)
    (fun x a slot b long sat apart read computed _ => ?_)
  change Contract.Fits 232 (Context.init _).words
  exact Context.set_fits _ _ (Nat.le_refl _)

theorem init_bounded : initHandler.toUpdateN.Bounded := by
  refine initHandler.bounded (fun p listed => ?_) (fun x long sat _ => ?_)
  · simp only [initHandler, List.mem_cons, List.not_mem_nil, or_false] at listed
    subst listed
    exact ⟨trivial, show 0 + 4 ≤ 232 by decide⟩
  · have data : 96 ≤ x.ix.size := long
    unfold initHandler
    dsimp only
    repeat'
      first
        | exact trivial
        | exact (show 8 + 32 ≤ x.ix.size by omega)
        | refine bind_bounded _ _ x ?_ (fun _ _ => ?_)

/-- An accepted `Init`: the settings are the ones that were sent and pass its check, on an account that was fresh and
that signed. -/
theorem init_accepted (d : Attempt PerpUpG0004.Matcher.entry 0 1) (ok : d.ok) :
    byteArrayReadU32 (d.c.acctOrEmpty (d.key 0)).data 0 = 0 ∧ d.key 0 ∈ d.sg ∧
      byteArrayReadU32 (d.account 0 (R := ByteArray) id).new.data 0 = Context.marker ∧
      (Context.readBytes (d.account 0 (R := ByteArray) id).new.data).portfolio = byteArrayReadPubkey d.ix 8 ∧
      (Context.readBytes (d.account 0 (R := ByteArray) id).new.data).marketId = byteArrayReadU64 d.ix 40 ∧
      Policy.settingsFit (byteArrayReadU64 d.ix 56) (byteArrayReadU64 d.ix 64) (byteArrayReadU64 d.ix 72)
        (byteArrayReadU64 d.ix 80) (byteArrayReadU64 d.ix 88) = true ∧
      (Context.readBytes (d.account 0 (R := ByteArray) id).new.data).depth = byteArrayReadU64 d.ix 48 ∧
      (Context.readBytes (d.account 0 (R := ByteArray) id).new.data).halfSpread = byteArrayReadU64 d.ix 56 ∧
      (Context.readBytes (d.account 0 (R := ByteArray) id).new.data).skew = byteArrayReadU64 d.ix 64 ∧
      (Context.readBytes (d.account 0 (R := ByteArray) id).new.data).slope = byteArrayReadU64 d.ix 72 ∧
      (Context.readBytes (d.account 0 (R := ByteArray) id).new.data).maxOi = byteArrayReadU64 d.ix 80 ∧
      (Context.readBytes (d.account 0 (R := ByteArray) id).new.data).baseCapacity = byteArrayReadU64 d.ix 88 := by
  have met := d.met (fun _ => initHandler) table init_row init_safe init_bounded ok (by decide) unique
  obtain ⟨_, _, specs, v, new, read, computed⟩ := met
  have ran := d.row table init_row ok unique
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (by decide)
  obtain ⟨_, v', new', _, -, read', computed', -, _, wrote⟩ :=
    Handler.ran_quiet (fun _ => initHandler) init_safe init_bounded (fun _ _ _ _ => rfl) d.fits ran (by decide)
  have vv : v' = v := Except.ok.inj (read'.symm.trans read)
  subst vv
  have nn : new' = new := Except.ok.inj (computed'.symm.trans computed)
  subst nn
  have same : new' = v' := (Except.ok.inj computed).symm
  subst same
  have sat := specs _ (List.Mem.head _)
  have fresh : byteArrayReadU32 (d.c.acctOrEmpty (d.key 0)).data 0 = 0 ∧ d.key 0 ∈ d.sg ∧
      (d.c.acctOrEmpty (d.key 0)).lamports ≠ 0 ∧ (d.c.acctOrEmpty (d.key 0)).data.size = 232 := by
    have held := (d.sat_record 0 freshSpec rfl rfl rfl rfl (UInt64.le_refl _)).mp sat
    exact ⟨held.2.2.2.2.2, held.2.1 rfl, held.2.2.1, held.2.2.2.2.1⟩
  have listed : (d.key 0, (initHandler.fields 0 new' d.c.slot new').words) ∈
      List.ofFn fun i : Fin 1 => (d.key (initHandler.targets i), (initHandler.fields i new' d.c.slot new').words) :=
    List.mem_ofFn.mpr ⟨0, rfl⟩
  have data := d.newData ok wrote listed (List.not_mem_nil) fresh.2.2.1 (R := ByteArray) id
  have bytes : (d.account 0 (R := ByteArray) id).new.data
      = applyWordsBytes (d.c.acctOrEmpty (d.key 0)).data (Context.init new').words :=
    (congrArg ChainAcct.data data).trans (afterWrites_data _ _)
  have fit : 232 ≤ (d.c.acctOrEmpty (d.key 0)).data.size := by omega
  have record := Context.readBytes_init (d.c.acctOrEmpty (d.key 0)).data new' fit
  have marker := Context.init_marker (d.c.acctOrEmpty (d.key 0)).data new' fit
  rw [← bytes] at record marker
  unfold initHandler at read
  dsimp only at read
  query_ok [Query.arg, argPubkey] at read
  obtain ⟨_, fits, rfl⟩ := read
  rw [record]
  exact ⟨fresh.1, fresh.2.1, marker, rfl, rfl, fits, rfl, rfl, rfl, rfl, rfl, rfl⟩

end PerpUpG0004.Matcher.Proofs
