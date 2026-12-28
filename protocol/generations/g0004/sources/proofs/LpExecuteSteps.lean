/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The parts of `Wrapper.executePriced` for a request to redeem: how many shares are paid (`payableShares`), the return of the
  shares, the decision between the two (`executeRedemption`), and what the refresh and the fee settlement before it leave of
  the 21 accounts. Nothing is assumed about what a called program writes.
-/
import PerpUpG0004.LpRedeemed

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.LpExecuteSteps

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls
open PerpUpG0004.LpFeesSettled PerpUpG0004.LpCreated PerpUpG0004.LpCohortCalls PerpUpG0004.LpCohortStages
open PerpUpG0004.LpRedeemSteps PerpUpG0004.LpRedeemed
open PerpUpG0004.LpCollected (role held unpaid Covered)
open PerpUpG0004.CallRules (Frames KeyApart address_same Steady)
open PerpUpG0004.CallFrame (Housed Lengths Sized housed_slots Same Spaced)

/-! ### The shares that are paid -/

instance (p x : UInt64) : Silent (productFits p x) := by silent [productFits]
instance (p x : UInt64) : Reads (productFits p x) := by only_reads [productFits]

theorem search_same {p low high r : UInt64} {s t : SvmState} (h : searchQuotient p low high s = .ok r t) : t = s := by
  unfold searchQuotient at h
  split at h
  · rename_i lt
    obtain ⟨fit, u, a, h⟩ := bind_ok.mp h
    obtain rfl := (reads a).symm
    split at h
    · exact search_same h
    · exact search_same h
  · exact (pure_ok.mp h).2
termination_by high.toNat - low.toNat
decreasing_by
  · exact search_up (by assumption)
  · exact search_down (by assumption)

theorem search_silent (p low high : UInt64) : Silent (searchQuotient p low high) := by
  unfold searchQuotient
  split
  · refine @silent_bind _ _ _ _ inferInstance (fun fits => ?_)
    split
    · exact search_silent ..
    · exact search_silent ..
  · infer_instance
termination_by high.toNat - low.toNat
decreasing_by
  · exact search_up (by assumption)
  · exact search_down (by assumption)

instance (p low high : UInt64) : Silent (searchQuotient p low high) := search_silent p low high
instance (x a b c d : UInt64) : Silent (payableShares x a b c d) := by silent [payableShares]

/-- The computation touches 40 bytes of new stack alone. -/
theorem payable_uses {x a b c d r : UInt64} {s t : SvmState} (h : payableShares x a b c d s = .ok r t) (room :
    40 ≤ s.stackSp.toNat) : Uses 40 s t := by
  unfold payableShares at h
  obtain ⟨terms, s0, al, h⟩ := bind_ok.mp h
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) room
  have n : (40 : UInt64).toNat = 40 := rfl
  have top : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toBitVec.isLt
  split at h
  · rw [(pure_ok.mp h).2]; exact us
  dsimp only at h
  split at h
  · rw [(pure_ok.mp h).2]; exact us
  split at h
  · rw [(pure_ok.mp h).2]; exact us
  obtain ⟨_, t1, w1, h⟩ := bind_ok.mp h
  obtain ⟨_, t2, w2, h⟩ := bind_ok.mp h
  obtain ⟨_, t3, w3, h⟩ := bind_ok.mp h
  obtain ⟨_, t4, w4, h⟩ := bind_ok.mp h
  obtain ⟨_, t5, w5, h⟩ := bind_ok.mp h
  have q := search_same h
  have q1 := store64_ok.mp w1; have q2 := store64_ok.mp w2; have q3 := store64_ok.mp w3; have q4 := store64_ok.mp w4
  have q5 := store64_ok.mp w5
  have fit : terms.toNat + 40 < 2 ^ 64 := by omega
  have u1 : Wrote terms.toNat 40 s0 t1 := by rw [q1]; exact in64 (by decide) fit
  have u2 : Wrote terms.toNat 40 t1 t2 := by rw [q2]; exact in64 (by decide) fit
  have u3 : Wrote terms.toNat 40 t2 t3 := by rw [q3]; exact in64 (by decide) fit
  have u4 : Wrote terms.toNat 40 t3 t4 := by rw [q4]; exact in64 (by decide) fit
  have u5 : Wrote terms.toNat 40 t4 t5 := by rw [q5]; exact in64 (by decide) fit
  rw [q]
  exact us.wrote ((((u1.also u2).also u3).also u4).also u5) (by omega)

theorem quotient_zero (b d : UInt64) : quotient 0 b d = 0 := by
  have h : productHigh 0 b = 0 := by simp [productHigh]
  unfold quotient
  rw [h]
  simp

theorem payable_zero {o t e q r : UInt64} {s u : SvmState} (h : payableShares 0 o t e q s = .ok r u) : r = 0 := by
  unfold payableShares at h
  obtain ⟨terms, s0, al, h⟩ := bind_ok.mp h
  dsimp only at h
  split at h
  · exact (pure_ok.mp h).1
  split at h
  · exact (pure_ok.mp h).1
  split at h
  · rw [quotient_zero] at h; exact (pure_ok.mp h).1
  obtain ⟨_, _, _, h⟩ := bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := bind_ok.mp h
  unfold searchQuotient at h
  rw [dite_eq_right (show ¬ (0 : UInt64) < 0 by decide)] at h
  exact (pure_ok.mp h).1

/-- What the program computes is the model's number of shares, for no more shares than there are ordinary ones. -/
theorem payable_ok {x A T E Q r : UInt64} {s t : SvmState} (h : payableShares x A T E Q s = .ok r t) (room : 40 ≤ s.stackSp.toNat)
    (le : x ≤ A) :
    r.toNat = LpModel.payable x.toNat A.toNat T.toNat E.toNat Q.toNat := by
  by_cases z : A.toNat = 0
  · have x0 : x = 0 := UInt64.toNat_inj.mp (by have := UInt64.le_iff_toNat_le.mp le; change _ = 0; omega)
    subst x0
    rw [payable_zero h]
    have := LpModel.payable_le (0 : UInt64).toNat A.toNat T.toNat E.toNat Q.toNat
    exact (Nat.le_zero.mp this).symm
  · obtain ⟨r', t', e, k⟩ := LpModel.payable_exact x A T E Q s (Nat.pos_of_ne_zero z) room
    rw [h] at e
    cases e
    exact k

/-! ### The shares go back -/

theorem raise_ran {f a : UInt64} {u : Unit} {s t : SvmState} (h : raise f a s = .ok u t) (hi : ACC_MEM_LO.toNat ≤ f.toNat ∧
    f.toNat + 8 < 2 ^ 64) : Ran 0 s t := by
  steps [raise] at h
  obtain ⟨-, rfl⟩ := h
  exact ((Uses.refl s).ran).wrote (wrote64 s hi.2) hi.1

theorem lower_ran {f a : UInt64} {u : Unit} {s t : SvmState} (h : lower f a s = .ok u t) (hi : ACC_MEM_LO.toNat ≤ f.toNat ∧
    f.toNat + 8 < 2 ^ 64) : Ran 0 s t := by
  obtain ⟨-, rfl⟩ := lower_ok h
  exact ((Uses.refl s).ran).wrote (wrote64 s hi.2) hi.1

/-- `recordEnd` leaves the stack in use as it is. -/
theorem record_ran {way pool request q m : UInt64} {u : Unit} {s t : SvmState} (h : recordEnd way q m s = .ok u t) (hp :
    s.readU64 (way + Way.pool) = pool)
    (hr : s.readU64 (way + Way.request) = request) (ap : Account pool) (ar : Account request) : Ran 0 s t := by
  have hi {x o : UInt64} (a : Account x) (l : o.toNat ≤ 4096) : ACC_MEM_LO.toNat ≤ (x + 88 + o).toNat ∧
    (x + 88 + o).toNat + 8 < 2 ^ 64 := by
    have := a.1; have := a.2; have := field_at a l; omega
  unfold recordEnd at h
  obtain ⟨_, _, l, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load64_ok.mp l
  obtain rfl := e.symm
  obtain ⟨_, _, l, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load64_ok.mp l
  obtain rfl := e.symm
  rw [hp, hr] at h
  simp only [data_at] at h
  obtain ⟨_, s1, r1, h⟩ := bind_ok.mp h
  obtain ⟨_, s2, r2, h⟩ := bind_ok.mp h
  have k2 := (raise_ran r1 (hi ap (by decide))).trans (raise_ran r2 (hi ap (by decide)))
  obtain ⟨_, _, l, h⟩ := bind_ok.mp h
  obtain rfl := (reads l).symm
  obtain ⟨_, _, l, h⟩ := bind_ok.mp h
  obtain rfl := (reads l).symm
  have last {z : SvmState} (k : Ran 0 s z) (h : (if (q != 0 || m != 0) = true then do
      storeU8 (request + 88) Req.state stateCollectible.toUInt8
      storeU64 (request + 88) Req.owedQuote q
      storeU64 (request + 88) Req.owedShares m
    else pure ()) z = .ok u t) : Ran 0 s t := by
    split at h
    · steps [store8_ok] at h
      subst h
      exact ((k.wrote (wrote8 _) (hi ar (by decide)).1).wrote (wrote64 _ (hi ar (by decide)).2) (hi ar (by decide)).1).wrote
        (wrote64 _ (hi ar (by decide)).2) (hi ar (by decide)).1
    · obtain ⟨-, rfl⟩ := pure_ok.mp h; exact k
  split at h
  · obtain ⟨_, s3, r3, h⟩ := bind_ok.mp h
    exact last (k2.trans (lower_ran r3 (hi ap (by decide)))) h
  · obtain ⟨_, s3, r3, h⟩ := bind_ok.mp h
    exact last (k2.trans (lower_ran r3 (hi ap (by decide)))) h

/-- The order of a return: the shares that do not stay owed, out of the share escrow into the owner's share account. None goes out
    for zero shares. -/
def giving (a : UInt64 → UInt64) (amount : UInt64) : List Calls := if amount = 0 then [] else [Asks ⟨a 11, a 19, a 2, a 17, a 1,
    amount⟩]

/-- `s` with the words that `recordEnd` writes when `shares` shares go back and `owed` of them stay owed. -/
def restoredAs (s : SvmState) (pool request owed shares : UInt64) : SvmState :=
  let b := ((s.writeU64 (pool + 88 + Pool.owedQuote) (s.readU64 (pool + 88 + Pool.owedQuote))).writeU64
    (pool + 88 + Pool.owedShares) (s.readU64 (pool + 88 + Pool.owedShares) + owed)).writeU64
      (pool + 88 + Pool.pendingRedeemShares) (s.readU64 (pool + 88 + Pool.pendingRedeemShares) - shares)
  if owed = 0 then b else ((b.writeU8 (request + 88 + Req.state) stateCollectible.toUInt8).writeU64
    (request + 88 + Req.owedQuote) 0).writeU64 (request + 88 + Req.owedShares) owed

theorem restore_ok {way pool request owed : UInt64} {u : Unit} {s t : SvmState} (h : recordEnd way 0 owed s = .ok u t) (hp :
    s.readU64 (way + Way.pool) = pool)
    (hr : s.readU64 (way + Way.request) = request) (ap : Account pool) (ar : Account request) (d : Aside pool request) (n :
      request ≠ pool)
    (kind : s.readU8 (request + 88 + Req.kind) ≠ 0) :
    (s.readU64 (pool + 88 + Pool.owedShares)).toNat + owed.toNat < 2 ^ 64 ∧ s.readU64 (request + 88 + Req.amount) ≤ s.readU64
      (pool + 88 + Pool.pendingRedeemShares) ∧
      t = restoredAs s pool request owed (s.readU64 (request + 88 + Req.amount)) := by
  have w (v m : UInt64) (l : m.toNat ≤ 4096) (y : SvmState) : (y.writeU64 (pool + 88 + m) v).readU64 (request + 88 + Req.amount) =
    y.readU64 (request + 88 + Req.amount) :=
    away_word ap ar d n l (by decide)
  have w8 (v m : UInt64) (l : m.toNat ≤ 4096) (y : SvmState) : (y.writeU64 (pool + 88 + m) v).readU8 (request + 88 + Req.kind) =
    y.readU8 (request + 88 + Req.kind) :=
    away_byte ap ar d n l (by decide)
  steps [recordEnd, data_at] at h
  rw [hp, hr] at h
  steps [raise] at h
  obtain ⟨-, g1, h⟩ := h
  rw [LpModel.held_exact, other_word s ap (by decide) (by decide) (by decide)] at g1
  rw [w8 _ _ (by decide), w8 _ _ (by decide), w _ _ (by decide), w _ _ (by decide), ite_eq_right (by simpa using kind),
    other_word s ap (by decide) (by decide) (by decide)] at h
  obtain ⟨_, _, l, h⟩ := bind_ok.mp h
  obtain ⟨least, rfl⟩ := lower_ok l
  rw [other_word _ ap (by decide) (by decide) (by decide), other_word _ ap (by decide) (by decide) (by decide)] at least h
  refine ⟨of_decide_eq_true g1, least, ?_⟩
  unfold restoredAs
  by_cases z : owed = 0
  · subst z
    simp only [ite_true]
    exact (pure_ok.mp h).2
  · rw [ite_eq_right z]
    rw [ite_eq_left (by simpa using z)] at h
    steps [pure_ok] at h
    exact h

/-- The four accounts that the order of a return names, and the two of them that it may write. -/
def Handed (s : SvmState) (arr y : UInt64) : Prop := y ∈ [role s arr 19, role s arr 2, role s arr 17, role s arr 1]
def Moved (s : SvmState) (arr y : UInt64) : Prop := y = role s arr 19 ∨ y = role s arr 17

/-- The states of an accepted return: `d` after the program's own words, `y` after the order. If the shares stay owed there is no
    order. -/
structure Returning (s t : SvmState) (arr owed : UInt64) (d y : SvmState) : Prop where
  whole : owed = 0 ∨ owed = s.readU64 (role s arr 14 + 88 + Req.amount)
  usable : owed ≠ s.readU64 (role s arr 14 + 88 + Req.amount) → Usable s (role s arr 17) (readPubkey s (role s arr 2 + 8))
    (readPubkey s (role s arr 15 + 8))
  owedFits : (s.readU64 (role s arr 1 + 88 + Pool.owedShares)).toNat + owed.toNat < 2 ^ 64
  waits : s.readU64 (role s arr 14 + 88 + Req.amount) ≤ s.readU64 (role s arr 1 + 88 + Pool.pendingRedeemShares)
  setting : settingOf d = settingOf s
  noted : ∀ b : UInt64, ACC_MEM_LO.toNat ≤ b.toNat → d.mem b = (restoredAs s (role s arr 1) (role s arr 14) owed (s.readU64
    (role s arr 14 + 88 + Req.amount))).mem b
  still : owed = s.readU64 (role s arr 14 + 88 + Req.amount) → y = d
  frames : Frames (Handed s arr) (Moved s arr) d y
  steady : ∀ K : UInt64 → Prop, (∀ x, Handed s arr x → K x) → Steady K d y
  closed : Closing y t (role s arr 20) (role s arr 14) (role s arr 15)

/-- **The return of the shares** of a request to redeem: at most one order, to the Token program. -/
theorem returned_runs {s : SvmState} {arr way : UInt64} (i : Input s arr 21) (p : Party s arr way) (stack : 528 ≤ s.stackSp.toNat)
    (kind : s.readU8 (role s arr 14 + 88 + Req.kind) ≠ 0) (other : role s arr 14 ≠ role s arr 1) :
    ∃ owed, Runs (giving (role s arr) (s.readU64 (role s arr 14 + 88 + Req.amount) - owed)) (fun t => ∃ d y, Returning s t arr
      owed d y)
      (returnAsset arr way (role s arr 14 + 88)) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high; have h3 := p.low; have h4 := p.high
  have a (j : UInt64) (l : j.toNat < 21) : Account (role s arr j) := i.acc j l
  unfold returnAsset
  refine Runs.pass fun _ _ l1 => ?_
  obtain ⟨rfl, q⟩ := load8_ok.mp l1
  obtain rfl := q.symm
  rw [ite_eq_right (by simpa using kind)]
  refine Runs.pass fun _ _ l1 => Runs.pass fun _ _ l2 => Runs.pass fun _ _ l3 => ?_
  obtain ⟨rfl, q⟩ := acc_ok.mp l1
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := acc_ok.mp l2
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := acc_ok.mp l3
  obtain rfl := q.symm
  unfold giveAssetBack
  refine Runs.pass fun _ _ l1 => Runs.pass fun _ _ l2 => Runs.pass fun owed _ ow => Runs.pass fun _ _ l3 => ⟨owed, ?_⟩
  obtain ⟨rfl, q⟩ := load64_ok.mp l1
  obtain rfl := q.symm
  rw [p.request, data_at] at l2 l3
  obtain ⟨rfl, q⟩ := load64_ok.mp l2
  obtain rfl := q.symm
  obtain ⟨q, whole, good⟩ := owed_ok ow
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := load8_ok.mp l3
  obtain rfl := q.symm
  rw [p.owner] at good
  rw [ite_eq_right (by simpa using kind)]
  refine .next fun _ b rec' => ?_
  have rb := record_ran rec' p.pool p.request (a 1 (by decide)) (a 14 (by decide))
  have hb := setting_ok rec'
  obtain ⟨fits, waits, eb⟩ := restore_ok rec' p.pool p.request (a 1 (by decide)) (a 14 (by decide)) (i.apart 1 14 (by decide) (by
    decide)) other kind
  unfold payAsset
  simp only [bind_assoc]
  refine .next fun args c al => .next fun _ c1 w1 => .next fun _ c2 w2 => .next fun _ _ l1 => .next fun _ _ l2 => ?_
  have q1 := rb.room; have q2 := rb.low
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) (by simp; omega)
  have hc := setting_ok al
  have n16 : (16 : UInt64).toNat = 16 := rfl
  obtain rfl := store64_ok.mp w1
  obtain rfl := store64_ok.mp w2
  have top : args.toNat + 16 < 2 ^ 64 := by omega
  have us' : Uses 16 b ((c.writeU64 (args + 0) (role s arr 2)).writeU64 (args + 8)
    (s.readU64 (role s arr 14 + 88 + Req.amount) - owed)) :=
    us.wrote ((in64 (n := 16) (by decide) top).also (in64 (by decide) top)) (by omega)
  have rc := rb.trans us'.ran
  have m0 : ((c.writeU64 (args + 0) (role s arr 2)).writeU64 (args + 8)
    (s.readU64 (role s arr 14 + 88 + Req.amount) - owed)).readU64 args = role s arr 2 := by
    have e8 : (args + 8).toNat = args.toNat + 8 := plus (by simp; omega)
    rw [(wrote64 _ (by omega)).r64 (by omega) (by omega), UInt64.add_zero]
    exact SvmState.readU64_writeU64_same ..
  have m8 : ((c.writeU64 (args + 0) (role s arr 2)).writeU64 (args + 8)
    (s.readU64 (role s arr 14 + 88 + Req.amount) - owed)).readU64 (args + 8) = s.readU64 (role s arr 14 + 88 + Req.amount) - owed :=
    SvmState.readU64_writeU64_same ..
  have hd : settingOf ((c.writeU64 (args + 0) (role s arr 2)).writeU64 (args + 8)
    (s.readU64 (role s arr 14 + 88 + Req.amount) - owed)) = settingOf s := hc.trans hb
  have sc := us'.low; have sr := us'.room
  have spc : ((c.writeU64 (args + 0) (role s arr 2)).writeU64 (args + 8)
    (s.readU64 (role s arr 14 + 88 + Req.amount) - owed)).stackSp = args := sp
  generalize (c.writeU64 (args + 0) (role s arr 2)).writeU64 (args + 8) (s.readU64 (role s arr 14 + 88 + Req.amount) - owed) =
    d at *
  obtain ⟨rfl, q⟩ := load64_ok.mp l1
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := load64_ok.mp l2
  obtain rfl := q.symm
  have e0 : way + Way.token = way := by unfold Way.token; exact UInt64.add_zero _
  have o8 : (way + Way.pool).toNat = way.toNat + 8 := plus (n := 8) (by simp; omega)
  have spn := congrArg UInt64.toNat spc
  rw [e0, (rc.r64 (by omega) (by omega)).trans p.token, (rc.r64 (by omega) (by omega)).trans p.pool]
  have go := escrow_runs (token := role s arr 11) (source := role s arr 19) (dest := role s arr 17) (pool := role s arr 1) (args :=
    args) (s := d)
    (c := Asks ⟨role s arr 11, role s arr 19, role s arr 2, role s arr 17, role s arr 1,
      s.readU64 (role s arr 14 + 88 + Req.amount) - owed⟩) (K := Handed s arr)
    (W := Moved s arr) (by omega) (by omega) ⟨by omega, by omega⟩ (a 19 (by decide)) (by
      rw [m0]; exact a 2 (by decide)) (a 17 (by decide)) (a 1 (by decide))
    (by rw [m0]; exact fun _ h => h) (.inl rfl) (.inr rfl) (by rintro _ (rfl | rfl); exact a 19 (by decide); exact a 17 (by decide))
      (fun _ _ _ h => by rw [m0, m8] at h; exact h)
  rw [m8] at go
  rw [← List.append_nil (giving _ _)]
  refine .part go.1 fun _ y ey => .done fun _ t et => ⟨d, y, whole, good, fits, waits, hd, fun g l => ?_, fun z => ?_, ?_, (go.2 _ _ ey).2.2, ?_⟩
  · rw [us'.mem g (by omega), eb]
  · unfold payFromEscrow at ey
    obtain ⟨_, _, l, ey⟩ := bind_ok.mp ey
    obtain ⟨rfl, q⟩ := load64_ok.mp l
    obtain rfl := q.symm
    rw [m8, z, UInt64.sub_self, ite_eq_right (by decide)] at ey
    exact (pure_ok.mp ey).2
  · exact (go.2 _ _ ey).2.1
  · have ry := rc.trans (go.2 _ _ ey).1
    have back {q : UInt64} (g1 : way.toNat ≤ q.toNat) (g2 : q.toNat + 8 ≤ way.toNat + 40) : y.readU64 q = s.readU64 q :=
      ry.r64 (by omega) (by omega)
    have o16 : (way + Way.owner).toNat = way.toNat + 16 := plus (n := 16) (by simp; omega)
    have o24 : (way + Way.request).toNat = way.toNat + 24 := plus (n := 24) (by simp; omega)
    have o32 : (way + Way.lot).toNat = way.toNat + 32 := plus (n := 32) (by simp; omega)
    exact ended_ok et ((back (by omega) (by omega)).trans p.request) ((back (by omega) (by omega)).trans p.owner)
      ((back (by omega) (by omega)).trans p.lot) (a 20 (by decide)) (a 14 (by decide)) (a 15 (by decide))
      (i.apart 20 15 (by decide) (by decide)) (i.apart 14 15 (by decide) (by decide)) (i.apart 20 14 (by decide) (by decide))

/-! ### The decision -/

/-- What a run with these figures decides: `returned`, or `paid` shares for `pay`, with `owed` of what leaves an escrow or the
    pool unpaid. -/
structure Outcome where
  returned : Bool
  paid : UInt64
  pay : UInt64
  owed : UInt64

/-- What the program has checked before it burns: `n` shares were asked for, `A` ordinary shares, `T` shares, the equity `E`, the
    profit `R` and the quote `Q` that may leave are the values at `v`. -/
structure Decided (n minOut maxForfeit flags A T E R Q : UInt64) (g : Outcome) : Prop where
  /-- The number of shares paid is the model's, for no more shares than there are ordinary ones. -/
  calculated : n ≤ A → g.paid.toNat = LpModel.payable n.toNat A.toNat T.toNat E.toNat Q.toNat
  payment : g.pay = shareOf g.paid E T
  forfeit : forfeitOf g.paid E R T ≤ maxForfeit
  asked : minOut ≤ g.pay ∧ (g.pay = 0 → flags &&& 1 ≠ 0)
  locks : n - g.paid ≠ 0 → flags &&& 4 = 0

/-- How the program chooses the outcome `g` in the state `s`, from the values at `v`: the shares paid are what `payableShares`
    returns there, and the payment and the branch are computed from them. So `s` fixes `returned`, `paid` and `pay`. -/
structure Chosen (s : SvmState) (arr v : UInt64) (g : Outcome) : Prop where
  paid : ∃ u, payableShares (s.readU64 (role s arr 14 + 88 + Req.amount)) (s.readU64 (v + PoolVal.ordinary))
    (s.readU64 (v + PoolVal.total)) (s.readU64 (v + PoolVal.equity)) (s.readU64 (v + PoolVal.available)) s = .ok g.paid u
  pay : g.pay = shareOf g.paid (s.readU64 (v + PoolVal.equity)) (s.readU64 (v + PoolVal.total))
  returned : g.returned = redemptionReturns g.pay (s.readU64 (role s arr 14 + 88 + Req.amount) - g.paid)
    (forfeitOf g.paid (s.readU64 (v + PoolVal.equity)) (s.readU64 (v + PoolVal.profit)) (s.readU64 (v + PoolVal.total)))
    (s.readU64 (role s arr 14 + 88 + Req.minOut)) (s.readU64 (role s arr 14 + 88 + Req.maxForfeit))
    (s.readU8 (role s arr 14 + 88 + Req.flags)).toUInt64

theorem Chosen.unique {s : SvmState} {arr v : UInt64} {g h : Outcome} (a : Chosen s arr v g) (b : Chosen s arr v h) :
    g.returned = h.returned ∧ g.paid = h.paid ∧ g.pay = h.pay := by
  obtain ⟨u, e⟩ := a.paid; obtain ⟨u', e'⟩ := b.paid
  rw [e] at e'
  have p : g.paid = h.paid := by injection e'
  have q : g.pay = h.pay := by rw [a.pay, b.pay, p]
  exact ⟨by rw [a.returned, b.returned, q, p], p, q⟩

theorem entry_uses {s t : SvmState} {arr way v lock : UInt64} (e : Entry s arr way v lock) (h : Uses 40 s t) (room :
    1272 ≤ s.stackSp.toNat) : Entry t arr way v lock := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := e.input.low; have h2 := e.input.high; have h3 := e.party.low; have h4 := e.party.high; have h5 := h.low; have h6 :=
    h.room; have h7 := e.values
  have r (j : UInt64) (l : j.toNat < 21) : role t arr j = role s arr j := e.input.same h.ran j l
  have a14 := (near (s := s) (e.input.acc 14 (by decide)) (by omega)).2
  have w (o : UInt64) (l : o.toNat ≤ 32) : t.readU64 (way + o) = s.readU64 (way + o) := by
    have : (way + o).toNat = way.toNat + o.toNat := plus (by omega)
    exact h.r64 (by omega) (by omega)
  have w0 : t.readU64 way = s.readU64 way := h.r64 (by omega) (by omega)
  refine ⟨e.input.keep h.ran, ⟨by omega, h4, ?_, ?_, ?_, ?_, ?_⟩, ⟨by omega, h7.2⟩, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [w0, r 11 (by decide)]; exact e.party.token
  · rw [w _ (by decide), r 1 (by decide)]; exact e.party.pool
  · rw [w _ (by decide), r 15 (by decide)]; exact e.party.owner
  · rw [w _ (by decide), r 14 (by decide)]; exact e.party.request
  · rw [w _ (by decide), r 20 (by decide)]; exact e.party.lot
  · rw [r 14 (by decide), h.byte a14 (by decide)]; exact e.kind
  · rw [r 14 (by decide), h.byte a14 (by decide)]; exact e.pending
  · rw [r 14 (by decide), r 1 (by decide)]; exact e.request
  · rw [r 20 (by decide), r 1 (by decide)]; exact e.lot
  · rw [r 14 (by decide), r 20 (by decide)]; exact e.reserved

/-- **The decision and what follows it**, from the values at `v` on. -/
theorem execute_runs {s : SvmState} {arr way v : UInt64} (e : Entry s arr way v 0) (stack : 1272 ≤ s.stackSp.toNat)
    (own : (s.readU8 (role s arr 14 + 88 + Req.flags)).toUInt64 &&& 4 = 0 → role s arr 20 ≠ role s arr 14) :
    ∃ g : Outcome, Runs (if g.returned then giving (role s arr) (s.readU64 (role s arr 14 + 88 + Req.amount) - g.owed)
        else redemption (acct s (arr + 8)) (role s arr) (s.readU64 (v + PoolVal.positioned))
          (s.readU64 (role s arr 14 + 88 + Req.amount)) g.pay g.owed)
      (fun t => Chosen s arr v g ∧ (g.returned = true ∧ (∃ z, Uses 40 s z ∧ settingOf z = settingOf s ∧ ∃ d y,
        Returning z t arr g.owed d y) ∨
        g.returned = false ∧ Decided (s.readU64 (role s arr 14 + 88 + Req.amount)) (s.readU64 (role s arr 14 + 88 + Req.minOut))
          (s.readU64 (role s arr 14 + 88 + Req.maxForfeit))
          (s.readU8 (role s arr 14 + 88 + Req.flags)).toUInt64 (s.readU64 (v + PoolVal.ordinary)) (s.readU64 (v + PoolVal.total))
            (s.readU64 (v + PoolVal.equity))
          (s.readU64 (v + PoolVal.profit)) (s.readU64 (v + PoolVal.available)) g ∧
          ∃ z, Uses 40 s z ∧ settingOf z = settingOf s ∧ Entry z arr way v (s.readU64 (role s arr 14 + 88 + Req.amount) - g.paid) ∧
            Granted z arr v g.pay (s.readU64 (role s arr 14 + 88 + Req.amount) - g.paid) g.owed ∧
            ∃ u y x, Stages z t arr way v g.pay (s.readU64 (role s arr 14 + 88 + Req.amount) - g.paid) g.owed u y x))
      (executeRedemption arr way (role s arr 14 + 88) v) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := e.input.low; have h2 := e.input.high; have h3 := e.party.high; have h4 := e.values
  haveI : Nonempty Outcome := ⟨⟨true, 0, 0, 0⟩⟩
  unfold executeRedemption
  refine Runs.pass fun _ _ l1 => Runs.pass fun _ _ l2 => Runs.pass fun _ _ l3 => Runs.pass fun _ _ l4 => Runs.pass fun _ _ l5 =>
    Runs.pass fun paid z eq => ?_
  obtain ⟨rfl, q⟩ := load64_ok.mp l1
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := load64_ok.mp l2
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := load64_ok.mp l3
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := load64_ok.mp l4
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := load64_ok.mp l5
  obtain rfl := q.symm
  have us := payable_uses eq (by omega)
  have hz := setting_ok eq
  have ez := entry_uses e us stack
  have qz := us.low; have qr := us.room
  have r (j : UInt64) (l : j.toNat < 21) : role z arr j = role s arr j := e.input.same us.ran j l
  have a14 := (near (s := s) (e.input.acc 14 (by decide)) (by omega)).2
  have req (o : UInt64) (l : o.toNat ≤ 4096) : z.readU64 (role s arr 14 + 88 + o) = s.readU64 (role s arr 14 + 88 + o) :=
    us.word a14 l
  have flg : z.readU8 (role s arr 14 + 88 + Req.flags) = s.readU8 (role s arr 14 + 88 + Req.flags) := us.byte a14 (by decide)
  have val (o : UInt64) (l : o.toNat ≤ 64) : z.readU64 (v + o) = s.readU64 (v + o) := by
    have : (v + o).toNat = v.toNat + o.toNat := plus (by omega)
    exact us.r64 (by omega) (by omega)
  have sl (j : UInt64) (l : j.toNat < 13) : acct z (arr + 8) j = acct s (arr + 8) j := by
    have e1 : (j + 1).toNat = j.toNat + 1 := plus (by simp; omega)
    rw [acct_role, acct_role]; exact r _ (by omega)
  refine Runs.pass fun _ _ l1 => ?_
  obtain ⟨rfl, q⟩ := load64_ok.mp l1
  obtain rfl := q.symm
  dsimp only
  refine Runs.pass fun _ _ l1 => Runs.pass fun _ _ l2 => Runs.pass fun _ _ l3 => ?_
  obtain ⟨rfl, q⟩ := load8_ok.mp l1
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := load64_ok.mp l2
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := load64_ok.mp l3
  obtain rfl := q.symm
  rw [flg, req _ (by decide), req _ (by decide), val _ (by decide)]
  split
  · rename_i go
    obtain ⟨owed, h⟩ := returned_runs ez.input ez.party (by omega) ez.kind ez.request
    have same : giving (role z arr) = giving (role s arr) := by
      funext x; unfold giving
      rw [r 11 (by decide), r 19 (by decide), r 2 (by decide), r 17 (by decide), r 1 (by decide)]
    rw [same, r 14 (by decide), req _ (by decide)] at h
    exact ⟨⟨true, paid, shareOf paid (s.readU64 (v + PoolVal.equity)) (s.readU64 (v + PoolVal.total)), owed⟩, h.1, fun x t run =>
      ⟨⟨⟨z, eq⟩, rfl, go.symm⟩, .inl ⟨rfl, z, us, hz, h.2 x t run⟩⟩⟩
  · rename_i go
    obtain ⟨f1, f2, f3, f4⟩ := LpModel.executed_redemption _ _ _ _ _ _ (Bool.not_eq_true _ ▸ go)
    have ez' : Entry z arr way v (s.readU64 (role s arr 14 + 88 + Req.amount) - paid) :=
      { ez with reserved := fun n => by rw [r 20 (by decide), r 14 (by decide)]; exact own (f4 n) }
    obtain ⟨owed, h⟩ := redeem_runs (pay := shareOf paid (s.readU64 (v + PoolVal.equity)) (s.readU64 (v + PoolVal.total))) ez'
    have same (x y p o : UInt64) (lp : (paidTo o p).toNat < 21) : redemption (acct z (arr + 8)) (role z arr) x y p o = redemption
      (acct s (arr + 8)) (role s arr) x y p o := by
      unfold redemption
      rw [burns_same sl, r 19 (by decide), r _ lp, LpCohortSettled.withdrawals_same sl]
    rw [same _ _ _ _ (by unfold paidTo; split <;> decide), r 14 (by decide), req _ (by decide), val _ (by decide)] at h
    refine ⟨⟨false, paid, shareOf paid (s.readU64 (v + PoolVal.equity)) (s.readU64 (v + PoolVal.total)), owed⟩, h.1, fun x t run =>
      ⟨⟨⟨z, eq⟩, rfl, (Bool.not_eq_true _ ▸ go : _ = false).symm⟩,
        .inr ⟨rfl, ⟨fun le => payable_ok eq (by omega) le, rfl, f1, ⟨f2, f3⟩, f4⟩, z, us, hz, ez', ?_⟩⟩⟩
    exact h.2 x t run

end PerpUpG0004.LpExecuteSteps
