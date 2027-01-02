/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  A holder's sale is accepted while the curve is open, if the accounts are what they stand for and the numbers fit (`Checked`, `Ready`,
  `Numbers`): the checks pass, the price is found, and the calls and the steps of the books are accepted. Both kinds of curve are
  covered, the last shares as well as some of them.
-/
import PerpUpG0004.CurveGoes
import PerpUpG0004.CurveRecordGoes
import PerpUpG0004.CurveSellGoes

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.CurveSells

open LeanSVM LeanSVM.Math LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Curve PerpUpG0004.CurveRecord
open PerpUpG0004.CurveHandlers hiding held
open PerpUpG0004.CurveGoes (IsCurve curve_goes)
open PerpUpG0004.LpSteps (Usable tokenProgram)
open PerpUpG0004.TokenTakes PerpUpG0004.CurveRecordGoes PerpUpG0004.CurveSellGoes

variable {P : UInt64 → UInt64} {s : SvmState}

/-! ### The price and the fee -/

theorem out_goes {c shares supply : UInt64} (s : SvmState) (some : 0 < shares.toNat)
    (fits : (s.readU64 (c + Crv.virtualShares)).toNat + shares.toNat < 2 ^ 64) :
    outFor c shares supply s = .ok (saleOut (s.readU8 (c + Crv.kind)) shares supply (s.readU64 (c + Crv.reserve)) (s.readU64 (c + Crv.virtualQuote))
      (s.readU64 (c + Crv.virtualShares))) s := by
  obtain ⟨v, run⟩ : ∃ v, outFor c shares supply s = .ok v s := by
    unfold outFor
    by_cases e : (shares == supply) = true
    · rw [ite_eq_left e]; exact ⟨_, rfl⟩
    rw [ite_eq_right e, after (load_byte _ _ _)]
    by_cases f : (s.readU8 (c + Crv.kind) == kindFair) = true
    · rw [ite_eq_left f]; exact ⟨_, rfl⟩
    have e1 : (s.readU64 (c + Crv.virtualShares) + shares).toNat = (s.readU64 (c + Crv.virtualShares)).toNat + shares.toNat := plus fits
    have most := (s.readU64 (c + Crv.virtualQuote)).toNat_lt
    obtain ⟨v, run, -⟩ := div_goes (a := shares) (b := s.readU64 (c + Crv.virtualQuote)) (d := s.readU64 (c + Crv.virtualShares) + shares) s (by omega)
      (Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (by omega))) most)
    rw [ite_eq_right f, after (load_word _ _ _), after (load_word _ _ _), after (add_goes s fits)]
    exact ⟨v, run⟩
  rw [run, (out_ok run).1]

theorem fee_goes {c out : UInt64} (s : SvmState) (rate : (s.readU64 (c + Crv.feeBps)).toNat ≤ 10000) :
    feeStep c out s = .ok (saleFee out (s.readU64 (c + Crv.feeBps))) s := by
  unfold feeStep saleFee
  by_cases z : (out == 0) = true
  · rw [ite_eq_left z, ite_eq_left (eq_of_beq z)]; rfl
  have most := out.toNat_lt
  have ten : BPS.toNat = 10000 := rfl
  have le : out.toNat * (s.readU64 (c + Crv.feeBps)).toNat ≤ out.toNat * 10000 := Nat.mul_le_mul_left _ rate
  have q : mulDiv64Ceil out (s.readU64 (c + Crv.feeBps)) BPS s =
      .ok (UInt64.ofNat ((out.toNat * (s.readU64 (c + Crv.feeBps)).toNat + BPS.toNat - 1) / BPS.toNat)) s := by
    rw [DslArith.mulDiv64Ceil_eval, ite_eq_left ⟨by decide, by rw [ten]; omega⟩]
  rw [ite_eq_right z, ite_eq_right (fun h => z (by rw [h]; rfl)), after (load_word _ _ _), after q]
  rfl

/-! ### What the sale asks of the numbers -/

/-- What the sale of `shares` takes from the reserve, and the fee out of it. -/
def outOf (s : SvmState) (P : UInt64 → UInt64) (shares : UInt64) : UInt64 :=
  saleOut (s.readU8 (P 1 + 88 + Crv.kind)) shares (s.readU64 (P 2 + 88 + 36)) (s.readU64 (P 1 + 88 + Crv.reserve)) (s.readU64 (P 1 + 88 + Crv.virtualQuote))
    (s.readU64 (P 1 + 88 + Crv.virtualShares))
def feeOf (s : SvmState) (P : UInt64 → UInt64) (shares : UInt64) : UInt64 := saleFee (outOf s P shares) (s.readU64 (P 1 + 88 + Crv.feeBps))
/-- The seller's part of the pot, which the own fee has joined; nothing in a fair launch. -/
def partOf (s : SvmState) (P : UInt64 → UInt64) (shares : UInt64) : UInt64 :=
  if Fair s (P 1) then 0 else partAmount (potAfter s (P 1) (feeOf s P shares)) shares (s.readU64 (P 2 + 88 + 36)) (issuedOf s (P 1))

/-- **What a sale of `shares` asks for, in numbers.** The seller holds them, the curve issued them; the escrows hold what the record
    says; the balances are below `2 ^ 63`; and the seller's minimum is met. -/
structure Numbers (s : SvmState) (P : UInt64 → UInt64) (shares least : UInt64) (flags : UInt8) : Prop where
  some : 0 < shares.toNat
  supplied : shares.toNat ≤ (s.readU64 (P 2 + 88 + 36)).toNat
  holds : shares.toNat ≤ held s (P 3)
  issued : shares.toNat ≤ (issuedOf s (P 1)).toNat
  room : (s.readU64 (P 1 + 88 + Crv.virtualShares)).toNat + shares.toNat < 2 ^ 64
  rate : (s.readU64 (P 1 + 88 + Crv.feeBps)).toNat ≤ 10000
  within : (outOf s P shares).toNat ≤ (s.readU64 (P 1 + 88 + Crv.reserve)).toNat
  escrow : (s.readU64 (P 1 + 88 + Crv.reserve)).toNat ≤ held s (P 5)
  fees : owed s (P 1) ≤ held s (P 7)
  carry : Remainder s (P 1)
  bounded : held s (P 5) + held s (P 6) + held s (P 7) < 2 ^ 63
  least_ : least.toNat ≤ (outOf s P shares - feeOf s P shares).toNat + (partOf s P shares).toNat
  zero : (outOf s P shares - feeOf s P shares).toNat + (partOf s P shares).toNat = 0 → flags = ACCEPT_ZERO

/-! ### From the price to the last entry in the books -/

/-- The end of `sell`, after the payments. -/
def sellBooks (c shares outstanding out fee : UInt64) : SolanaM Unit := do
  sellRecord c shares out fee
  if shares == outstanding then
    startCurve c
    capPot c
    retire c
  else capPot c

theorem SameCounters.owed_ {s t : SvmState} {x : UInt64} (h : SameCounters s t x) : owed t x = owed s x := by
  unfold owed kept at_
  rw [h.buffer, h.pot, h.poolPart, h.protocol, h.ownerless]

theorem books_go {x shares outstanding out fee : UInt64} {s : SvmState} (a : Account x) (fits : (s.readU64 (x + 88 + Crv.virtualShares)).toNat + shares.toNat < 2 ^ 64)
    (small : owed s x < 2 ^ 64) : ∃ t, sellBooks (x + 88) shares outstanding out fee s = .ok () t := by
  obtain ⟨t1, h1⟩ := sale_goes (out := out) (fee := fee) a fits
  have o1 := SameCounters.owed_ (sale_recorded a h1).1
  unfold sellBooks
  rw [after h1]
  by_cases e : (shares == outstanding) = true
  · obtain ⟨t2, h2⟩ := start_goes (x + 88) t1
    have o2 := SameCounters.owed_ (restart_recorded a h2).1
    obtain ⟨t3, h3⟩ := cap_goes (s := t2) a (by omega)
    obtain ⟨k1, k2, -⟩ := pot_capped_owed a h3
    have k3 : at_ t3 x Crv.ownerlessHeld = at_ t2 x Crv.ownerlessHeld := (outside_same a (pot_capped a h3).2.2).2.1
    have o3 : owed t3 x = owed t2 x := by unfold owed; rw [k1, k2, k3]
    obtain ⟨t4, h4⟩ := retire_goes (s := t3) a (by omega)
    rw [ite_eq_left e, after h2, after h3]
    exact ⟨t4, h4⟩
  · rw [ite_eq_right e]
    exact cap_goes a (by omega)

/-- The middle of `sell`: from the price on. -/
def sellMoney (arr data c : UInt64) (shares outstanding : UInt64) (flags : UInt8) (reserve : UInt64) : SolanaM Unit := do
  let out ← outFor c shares outstanding
  let fee ← feeStep c out
  let least ← loadU64 data 9
  shareFee c fee
  let part ← takePart c shares outstanding
  let total ← add (out - fee) part
  SolanaM.require (total > 0 || flags == ACCEPT_ZERO) errSellZero
  SolanaM.require (total >= least) errSellMinimum
  SolanaM.require (out <= reserve) errLedger
  SolanaM.require ((← balance (← Curve.acc arr 5)) >= reserve) errLedger
  sellSettle arr shares (out - fee) fee
  payPart arr part
  sellBooks c shares outstanding out fee

instance (c a : UInt64) : Leaves (shareFee c a) := by leaves_ [shareFee, credit, Curve.add]
instance (c a b : UInt64) : Leaves (takePart c a b) := by
  unfold takePart
  repeat' (first | with_reducible refine @leaves_bind _ _ _ _ ?_ (fun _ => ?_) | infer_instance | split)

/-- The calls of a sale leave the whole record as it is. -/
theorem record_word {t : SvmState} (g : Ground P s) (m : Moved P False s t) (o : UInt64) (l : o.toNat ≤ 680) :
    t.readU64 (P 1 + 88 + o) = s.readU64 (P 1 + 88 + o) := by
  have a := g.acc 1 (by decide)
  have a1 := a.1; have a2 := a.2
  have e := g.data (i := 1) (by decide) (o := o) (by omega)
  have d2 := g.apart 1 2 (by decide) (by decide) (by decide); have d3 := g.apart 1 3 (by decide) (by decide) (by decide)
  have d5 := g.apart 1 5 (by decide) (by decide) (by decide); have d6 := g.apart 1 6 (by decide) (by decide) (by decide)
  have d7 := g.apart 1 7 (by decide) (by decide) (by decide)
  refine read64_same (by omega) fun x l1 l2 => m.mem x (by omega) ?_
  unfold Touch
  rintro (⟨h, -⟩ | h | h | h | h | h)
  · exact h
  all_goals omega

theorem money_goes {arr data shares : UInt64} {flags : UInt8} (r : Ready P s) (l : Listed P arr s) (n : Numbers s P shares (s.readU64 (data + 9)) flags)
    (room : 2048 ≤ s.stackSp.toNat) :
    ∃ t, sellMoney arr data (P 1 + 88) shares (s.readU64 (P 2 + 88 + 36)) flags (s.readU64 (P 1 + 88 + Crv.reserve)) s = .ok () t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have a1 := r.ground.acc 1 (by decide)
  have g := r.ground
  have a11 := a1.1
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13⟩ := n
  have run1 := out_goes (c := P 1 + 88) (shares := shares) (supply := s.readU64 (P 2 + 88 + 36)) s n1 n5
  have run2 := fee_goes (c := P 1 + 88) (out := outOf s P shares) s n6
  have charged := saleFee_bound (outOf s P shares) (s.readU64 (P 1 + 88 + Crv.feeBps))
  have part_ : partOf s P shares = if Fair s (P 1) then 0 else
    partAmount (potAfter s (P 1) (feeOf s P shares)) shares (s.readU64 (P 2 + 88 + 36)) (issuedOf s (P 1)) := rfl
  change outFor _ _ _ s = .ok (outOf s P shares) s at run1
  change feeStep _ _ s = .ok (feeOf s P shares) s at run2
  have below : (feeOf s P shares).toNat ≤ (outOf s P shares).toNat := charged.2
  generalize outOf s P shares = out at *
  generalize feeOf s P shares = fee at *
  have net : (out - fee).toNat + fee.toNat = out.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr below)]; omega
  obtain ⟨rest, hr⟩ : ∃ r, r = out - fee := ⟨_, rfl⟩
  rw [← hr] at net n12 n13
  -- the fee is shared and the seller's part leaves the pot
  obtain ⟨b1, h1⟩ := share_goes (s := s) (amount := fee) a1 n10 (by omega)
  have o1 := fee_shared_owed a1 n10 h1
  obtain ⟨pw, w1⟩ := fee_words a1 h1
  have same1 := (outside_same a1 w1).2.2.2
  obtain ⟨v, b2, h2⟩ := part_goes (x := P 1) (shares := shares) (outstanding := s.readU64 (P 2 + 88 + 36)) b1 n1 (by rw [same1]; exact n4)
  obtain ⟨o2, v2, w2⟩ := part_taken_owed a1 h2 (by rw [same1]; exact n4)
  obtain ⟨fair2, other2⟩ := part_taken h2
  have kind1 : Fair b1 (P 1) ↔ Fair s (P 1) := by
    have big := a1.2
    have e := field_at a1 (o := Crv.kind) (by decide)
    have n14 : Crv.kind.toNat = 14 := rfl
    unfold Fair
    rw [show b1.readU8 (P 1 + 88 + Crv.kind) = s.readU8 (P 1 + 88 + Crv.kind) from w1.mem _ (by omega)]
  have hv : v = partOf s P shares := by
    rw [part_]
    by_cases f : Fair b1 (P 1)
    · rw [ite_eq_left (kind1.mp f)]; exact (fair2 f).1
    · rw [ite_eq_right (fun h => f (kind1.mpr h)), (other2 f).1, pw, same1]
  rw [← hv] at n12 n13
  have small : v.toNat ≤ held s (P 7) + fee.toNat := by
    have : at_ b1 (P 1) Crv.pot ≤ owed b1 (P 1) := by unfold owed kept; omega
    omega
  have w := w1.also w2
  have m2 : Moved P True s b2 := by
    refine ⟨(left h1).trans (left h2), by rw [w.sp]; exact Nat.le_refl _, fun y h f => w.mem y ?_⟩
    unfold Touch at f
    have : ¬ ((P 1).toNat + 696 ≤ y.toNat ∧ y.toNat < (P 1).toNat + 728) := fun h => f (.inl ⟨trivial, h⟩)
    omega
  have keep : Stack s b2 := fun y h1 h2 => w.mem y (by omega)
  have sp2 := congrArg UInt64.toNat w.sp
  have r2 := r.next m2
  have l2 : Listed P arr b2 := l.keep m2.low keep
  have H (k : UInt64) (lk : k.toNat < 9) (f : Free k 152 8) : held b2 (P k) = held s (P k) :=
    congrArg UInt64.toNat (m2.dword g k 64 lk ⟨by decide, f⟩)
  have far (k : UInt64) (lk : k.toNat < 9) (nk : k ≠ 1) (o : UInt64) (ho : o.toNat ≤ 900) : b2.readU64 (P k + 88 + o) = s.readU64 (P k + 88 + o) := by
    have ak := g.acc k lk
    have k1 := ak.1; have k2 := ak.2
    have e := g.data lk (o := o) (by omega)
    have d := g.apart k 1 lk (by decide) nk
    exact read64_same (by omega) fun x l1 l2 => w.mem x (by omega)
  have f3 : held b2 (P 3) = held s (P 3) := congrArg UInt64.toNat (far 3 (by decide) (by decide) 64 (by decide))
  have f5 : held b2 (P 5) = held s (P 5) := congrArg UInt64.toNat (far 5 (by decide) (by decide) 64 (by decide))
  have f6 : held b2 (P 6) = held s (P 6) := congrArg UInt64.toNat (far 6 (by decide) (by decide) 64 (by decide))
  have f7 : held b2 (P 7) = held s (P 7) := congrArg UInt64.toNat (far 7 (by decide) (by decide) 64 (by decide))
  have f2 := far 2 (by decide) (by decide) 36 (by decide)
  have sum : (rest + v).toNat = rest.toNat + v.toNat := plus (by omega)
  -- the payments
  obtain ⟨b3, h3, d⟩ := settle_goes (shares := shares) (net := rest) (fee := fee) r2 l2 (by omega) (by omega) (by rw [f2]; exact n2) (by omega) (by omega) (by omega)
  have d6 := d.dest; have d7 := d.fees; have dr := d.room
  have r3 := r2.next d.moved
  have l3 := l2.keep d.moved.low d.stack
  obtain ⟨b4, h4, m4, -⟩ := part_paid (part := v) r3 l3 (by omega) (by omega) (by omega)
  have calls := d.moved.trans m4
  -- the books
  have vs : b4.readU64 (P 1 + 88 + Crv.virtualShares) = s.readU64 (P 1 + 88 + Crv.virtualShares) :=
    (record_word r2.ground calls _ (by decide)).trans (at_same a1 (by decide) w (.inl (by decide)))
  have o4 : owed b4 (P 1) = owed b2 (P 1) := by
    unfold owed kept at_
    rw [record_word r2.ground calls Crv.buffer (by decide), record_word r2.ground calls Crv.pot (by decide), record_word r2.ground calls Crv.poolPart (by decide),
      record_word r2.ground calls Crv.protocol (by decide), record_word r2.ground calls Crv.ownerlessHeld (by decide)]
  obtain ⟨t, h5⟩ := books_go (s := b4) (shares := shares) (outstanding := s.readU64 (P 2 + 88 + 36)) (out := out) (fee := fee) a1 (by rw [vs]; exact n5) (by omega)
  refine ⟨t, ?_⟩
  unfold sellMoney
  rw [after run1, after run2, ← hr, after (load_word data 9 s), after h1, after h2, after (add_goes b2 (by omega)), after (a := ()) (require_ok.mpr ⟨?_, rfl⟩),
    after (a := ()) (require_ok.mpr ⟨decide_eq_true (UInt64.le_iff_toNat_le.mpr (by rw [sum]; exact n12)), rfl⟩),
    after (a := ()) (require_ok.mpr ⟨decide_eq_true (UInt64.le_iff_toNat_le.mpr n7), rfl⟩), after (l2.get (i := 5) (by decide)),
    after (show balance (P 5) b2 = .ok (b2.readU64 (P 5 + 88 + 64)) b2 from rfl),
    after (a := ()) (require_ok.mpr ⟨decide_eq_true (UInt64.le_iff_toNat_le.mpr (by unfold held at f5 n8; omega)), rfl⟩), after h3, after h4]
  · exact h5
  · rw [Bool.or_eq_true]
    by_cases z : rest.toNat + v.toNat = 0
    · exact .inr (beq_iff_eq.mpr (n13 z))
    · exact .inl (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by rw [sum]; change 0 < _; omega)))

/-! ### The checks -/

theorem is_go (p a b c d : UInt64) (s : SvmState) : Curve.keyIs p a b c d s = .ok (decide (readPubkey s p = ⟨a, b, c, d⟩)) s := by
  have e : (s.readU64 (p + 0) == a && s.readU64 (p + 8) == b && s.readU64 (p + 16) == c && s.readU64 (p + 24) == d)
      = decide (readPubkey s p = ⟨a, b, c, d⟩) := by
    rw [UInt64.add_zero, Bool.eq_iff_iff]; simp [readPubkey, and_assoc]
  unfold Curve.keyIs
  rw [after (load_word _ _ _), after (load_word _ _ _), after (load_word _ _ _), after (load_word _ _ _), ← e]
  rfl

theorem same_go (p q : UInt64) (s : SvmState) : pubkeyEq p q s = .ok (decide (readPubkey s p = readPubkey s q)) s :=
  (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩

theorem signer_go {a : UInt64} (h : s.readU8 (a + 1) ≠ 0) : Curve.requireSigner a s = .ok () s :=
  bind_ok.mpr ⟨_, s, signer_ok.mpr ⟨rfl, rfl⟩, require_ok.mpr ⟨by simpa using h, rfl⟩⟩
theorem write_go {a : UInt64} (h : s.readU8 (a + 2) ≠ 0) : Curve.requireWritable a s = .ok () s :=
  bind_ok.mpr ⟨_, s, writable_ok.mpr ⟨rfl, rfl⟩, require_ok.mpr ⟨by simpa using h, rfl⟩⟩
theorem key_go {a key err : UInt64} (h : readPubkey s (a + 8) = readPubkey s key) : Curve.requireKey a key err s = .ok () s :=
  bind_ok.mpr ⟨_, s, same_go _ _ s, require_ok.mpr ⟨decide_eq_true h, rfl⟩⟩

def systemId : Pubkey := ⟨0, 0, 0, 0⟩
def incinerator : Pubkey := ⟨INCINERATOR_0, INCINERATOR_1, INCINERATOR_2, INCINERATOR_3⟩
def quoteMint : Pubkey := ⟨QUOTE_MINT_0, QUOTE_MINT_1, QUOTE_MINT_2, QUOTE_MINT_3⟩

theorem account_go {a : UInt64} {mint owner : Pubkey} (h : Usable s a mint owner) : isTokenAccount a s = .ok true s := by
  refine bind_ok.mpr ⟨true, s, (is_go _ _ _ _ _ s).trans ?_, bind_ok.mpr ⟨_, s, len_ok.mpr ⟨rfl, rfl⟩, pure_ok.mpr ⟨?_, rfl⟩⟩⟩
  · rw [decide_eq_true (show readPubkey s (AccountView.ownerPtr a) = _ from h.1)]
  · rw [show s.readU64 (a + 80) = Curve.tokenSize from h.2.1]; rfl

theorem is_not {p : Prop} [Decidable p] (n : ¬ p) : (!decide p) = true := by rw [decide_eq_false n]; rfl

/-- The seller's shares may be burned: their owner is neither the system program nor the incinerator. -/
theorem burn_source_go {a : UInt64} {mint owner : Pubkey} (h : Usable s a mint owner) (n1 : owner ≠ systemId) (n2 : owner ≠ incinerator) :
    burnSource a s = .ok () s := by
  have o : readPubkey s (AccountView.dataPtr a + Tok.owner) = owner := h.2.2.2.1
  unfold burnSource systemKey incineratorKey
  rw [after (account_go h), after (a := ()) (require_ok.mpr ⟨rfl, rfl⟩), after (is_go _ _ _ _ _ s), after (a := ()) (require_ok.mpr ⟨?_, rfl⟩), after (is_go _ _ _ _ _ s)]
  · refine require_ok.mpr ⟨?_, rfl⟩
    rw [o]; exact is_not n2
  · rw [o]; exact is_not n1

/-- **The account that is paid**: of the quote token, usable, without a delegate and without a close authority. Its owner is not the
    curve, the Curve's program, the System program, the incinerator or the account itself. That somebody can sign for the owner is
    not part of it. -/
structure PaidTo (s : SvmState) (a quote curve program : UInt64) (owner : Pubkey) : Prop where
  usable : Usable s a (readPubkey s (quote + 8)) owner
  delegate : s.readU32 (a + 88 + 72) = 0
  close : s.readU32 (a + 88 + 129) = 0
  curve : owner ≠ readPubkey s (curve + 8)
  program : owner ≠ readPubkey s program
  system : owner ≠ systemId
  burned : owner ≠ incinerator
  itself : owner ≠ readPubkey s (a + 8)

theorem payout_go {a quote curve program : UInt64} {owner : Pubkey} (h : PaidTo s a quote curve program owner) :
    userAccount a (quote + 8) (curve + 8) program s = .ok () s := by
  have o : readPubkey s (a + 88 + Tok.owner) = owner := h.usable.2.2.2.1
  have plain : plainAccount a (quote + 8) errUserToken s = .ok (a + 88) s := by
    have t : tokenAccount a (quote + 8) errUserToken s = .ok (a + 88) s := by
      unfold tokenAccount
      rw [after (account_go h.usable), after (a := ()) (require_ok.mpr ⟨rfl, rfl⟩)]
      refine bind_ok.mpr ⟨_, s, same_go _ _ s, bind_ok.mpr ⟨(), s, require_ok.mpr ⟨decide_eq_true h.usable.2.2.1, rfl⟩, bind_ok.mpr ⟨_, s, load8_ok.mpr ⟨rfl, rfl⟩,
        bind_ok.mpr ⟨(), s, require_ok.mpr ⟨beq_iff_eq.mpr h.usable.2.2.2.2, rfl⟩, pure_ok.mpr ⟨rfl, rfl⟩⟩⟩⟩⟩
    unfold plainAccount
    rw [after t]
    exact bind_ok.mpr ⟨_, s, load32_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨(), s, require_ok.mpr ⟨beq_iff_eq.mpr h.delegate, rfl⟩,
      bind_ok.mpr ⟨_, s, load32_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨(), s, require_ok.mpr ⟨beq_iff_eq.mpr h.close, rfl⟩, pure_ok.mpr ⟨rfl, rfl⟩⟩⟩⟩⟩
  unfold userAccount systemKey incineratorKey
  rw [after plain]
  refine bind_ok.mpr ⟨_, s, same_go _ _ s, bind_ok.mpr ⟨(), s, require_ok.mpr ⟨is_not (by rw [o]; exact h.curve), rfl⟩, ?_⟩⟩
  refine bind_ok.mpr ⟨_, s, same_go _ _ s, bind_ok.mpr ⟨(), s, require_ok.mpr ⟨is_not (by rw [o]; exact h.program), rfl⟩, ?_⟩⟩
  refine bind_ok.mpr ⟨_, s, is_go _ _ _ _ _ s, bind_ok.mpr ⟨(), s, require_ok.mpr ⟨is_not (by rw [o]; exact h.system), rfl⟩, ?_⟩⟩
  refine bind_ok.mpr ⟨_, s, is_go _ _ _ _ _ s, bind_ok.mpr ⟨(), s, require_ok.mpr ⟨is_not (by rw [o]; exact h.burned), rfl⟩, ?_⟩⟩
  exact bind_ok.mpr ⟨_, s, same_go _ _ s, require_ok.mpr ⟨is_not (by rw [o]; exact h.itself), rfl⟩⟩

/-- **What the Curve checks of the nine accounts:** the seller signed, six accounts may be written, the two programs' tokens are the
    right ones, the record is a curve's at its own address, and the curve is open. -/
structure Checked (s : SvmState) (P : UInt64 → UInt64) (program : UInt64) (owner : Pubkey) : Prop where
  signed : s.readU8 (P 0 + 1) ≠ 0
  writes : ∀ i ∈ ([1, 2, 3, 5, 6, 7] : List UInt64), s.readU8 (P i + 2) ≠ 0
  quote : readPubkey s (P 4 + 8) = quoteMint
  curve : IsCurve s (P 1) program
  opened : s.readU8 (P 1 + 88 + Crv.phase) = phaseOpen
  shares : readPubkey s (P 2 + 8) = readPubkey s (P 1 + 88 + Crv.shareMint)
  escrow : readPubkey s (P 5 + 8) = readPubkey s (P 1 + 88 + Crv.escrow)
  fees : readPubkey s (P 7 + 8) = readPubkey s (P 1 + 88 + Crv.feeEscrow)
  seller : readPubkey s (P 0 + 8) ≠ systemId ∧ readPubkey s (P 0 + 8) ≠ incinerator
  paid : PaidTo s (P 6) (P 4) (P 1) program owner

theorem trade_goes {arr program : UInt64} {owner : Pubkey} (c : Checked s P program owner) (l : Listed P arr s) (token : readPubkey s (P 8 + 8) = tokenProgram) :
    tradeAccounts arr s = .ok () s := by
  have w {i : UInt64} (m : i ∈ ([1, 2, 3, 5, 6, 7] : List UInt64)) : Curve.requireWritable (P i) s = .ok () s := write_go (c.writes i m)
  have q : Curve.requireQuote (P 4) s = .ok () s :=
    bind_ok.mpr ⟨_, s, is_go _ _ _ _ _ s, require_ok.mpr ⟨decide_eq_true c.quote, rfl⟩⟩
  have t : Curve.requireToken (P 8) s = .ok () s :=
    bind_ok.mpr ⟨_, s, is_go _ _ _ _ _ s, require_ok.mpr ⟨decide_eq_true token, rfl⟩⟩
  unfold tradeAccounts
  rw [after (l.get (i := 0) (by decide)), after (signer_go c.signed), after (l.get (i := 1) (by decide)), after (w (i := 1) (by decide)),
    after (l.get (i := 2) (by decide)), after (w (i := 2) (by decide)), after (l.get (i := 3) (by decide)), after (w (i := 3) (by decide)),
    after (l.get (i := 5) (by decide)), after (w (i := 5) (by decide)), after (l.get (i := 6) (by decide)), after (w (i := 6) (by decide)),
    after (l.get (i := 7) (by decide)), after (w (i := 7) (by decide)), after (l.get (i := 4) (by decide)), after q, after (l.get (i := 8) (by decide))]
  exact t

theorem tokens_go {arr : UInt64} (l : Listed P arr s) (h2 : readPubkey s (P 2 + 8) = readPubkey s (P 1 + 88 + Crv.shareMint))
    (h5 : readPubkey s (P 5 + 8) = readPubkey s (P 1 + 88 + Crv.escrow)) (h7 : readPubkey s (P 7 + 8) = readPubkey s (P 1 + 88 + Crv.feeEscrow)) :
    curveTokens arr (P 1 + 88) s = .ok () s := by
  unfold curveTokens
  rw [after (l.get (i := 2) (by decide)), after (key_go h2), after (l.get (i := 5) (by decide)), after (key_go h5), after (l.get (i := 7) (by decide))]
  exact key_go h7

/-! ### The whole sale -/

instance (v i p l : UInt64) : Leaves (Curve.part v i p l) := by leaves_ [Curve.part]
instance (p k : UInt64) (i : UInt16) (g t : UInt64) : Leaves (indexedDiff p k i g t) := by leaves_ [indexedDiff, addressTail]
instance (a p : UInt64) : Leaves (curveRecord a p) := by leaves_ [curveRecord, Curve.record]

/-- The same accounts give the same numbers. -/
theorem Numbers.keep {t : SvmState} {shares least : UInt64} {flags : UInt8} (n : Numbers s P shares least flags) (g : Ground P s)
    (h : ∀ y : UInt64, ACC_MEM_LO.toNat ≤ y.toNat → t.mem y = s.mem y) : Numbers t P shares least flags := by
  have w (o : UInt64) (l : o.toNat ≤ 900) : t.readU64 (P 1 + 88 + o) = s.readU64 (P 1 + 88 + o) := above g h (by decide) o l
  have b {k : UInt64} (lk : k.toNat < 9) : held t (P k) = held s (P k) := congrArg UInt64.toNat (above g h lk 64 (by decide))
  have sup : t.readU64 (P 2 + 88 + 36) = s.readU64 (P 2 + 88 + 36) := above g h (by decide) 36 (by decide)
  have kind : t.readU8 (P 1 + 88 + Crv.kind) = s.readU8 (P 1 + 88 + Crv.kind) := by
    have a := (g.acc 1 (by decide)).1
    have e := g.data (i := 1) (by decide) (o := Crv.kind) (by decide)
    exact h _ (by omega)
  have iss : issuedOf t (P 1) = issuedOf s (P 1) := by unfold issuedOf; rw [w Crv.target (by decide), w Crv.virtualShares (by decide)]
  have ow : owed t (P 1) = owed s (P 1) := by
    unfold owed kept at_
    rw [w Crv.buffer (by decide), w Crv.pot (by decide), w Crv.poolPart (by decide), w Crv.protocol (by decide), w Crv.ownerlessHeld (by decide)]
  have o : outOf t P shares = outOf s P shares := by
    unfold outOf
    rw [kind, sup, w Crv.reserve (by decide), w Crv.virtualQuote (by decide), w Crv.virtualShares (by decide)]
  have f : feeOf t P shares = feeOf s P shares := by unfold feeOf; rw [o, w Crv.feeBps (by decide)]
  have p : partOf t P shares = partOf s P shares := by
    have e : Fair t (P 1) ↔ Fair s (P 1) := by unfold Fair; rw [kind]
    have q : potAfter t (P 1) (feeOf s P shares) = potAfter s (P 1) (feeOf s P shares) := by
      unfold potAfter; rw [w Crv.pot (by decide), w Crv.carry (by decide)]
    unfold partOf
    rw [f, q, iss, sup]
    by_cases z : Fair s (P 1)
    · rw [ite_eq_left z, ite_eq_left (e.mpr z)]
    · rw [ite_eq_right z, ite_eq_right (fun h => z (e.mp h))]
  exact ⟨n.some, by rw [sup]; exact n.supplied, by rw [b (by decide)]; exact n.holds, by rw [iss]; exact n.issued,
    by rw [w Crv.virtualShares (by decide)]; exact n.room, by rw [w Crv.feeBps (by decide)]; exact n.rate, by rw [o, w Crv.reserve (by decide)]; exact n.within,
    by rw [w Crv.reserve (by decide), b (by decide)]; exact n.escrow, by rw [ow, b (by decide)]; exact n.fees,
    by unfold Remainder at_; rw [w Crv.carry (by decide)]; exact n.carry, by rw [b (by decide), b (by decide), b (by decide)]; exact n.bounded,
    by rw [o, f, p]; exact n.least_, by rw [o, f, p]; exact n.zero⟩

theorem sell_split (arr data program : UInt64) : sell arr data program = (do
    tradeAccounts arr
    let flags ← loadU8 data 17
    SolanaM.require (flags <= ACCEPT_ZERO) errMalformed
    let curve ← Curve.acc arr 1
    let c ← curveRecord curve program
    SolanaM.require ((← loadU8 c Crv.phase) == phaseOpen) errSellPhase
    curveTokens arr c
    let shares ← loadU64 data 1
    let outstanding ← supply (← Curve.acc arr 2)
    SolanaM.require (shares > 0 && shares <= outstanding) errSellShares
    burnSource (← Curve.acc arr 3)
    let quote ← keyAt arr 4
    userAccount (← Curve.acc arr 6) quote (AccountView.keyPtr curve) program
    let reserve ← loadU64 c Crv.reserve
    sellMoney arr data c shares outstanding flags reserve) := by
  unfold sell sellMoney sellBooks
  simp only [fee_bind]

/-- **A holder's sale is accepted** while the curve is open: the accounts are what they stand for and may be passed on, and the
    numbers fit. -/
theorem sell_accepts {arr data program : UInt64} {owner : Pubkey} (c : Checked s P program owner) (r : Ready P s) (l : Listed P arr s)
    (n : Numbers s P (s.readU64 (data + 1)) (s.readU64 (data + 9)) (s.readU8 (data + 17))) (flags : s.readU8 (data + 17) ≤ ACCEPT_ZERO)
    (room : 4096 ≤ s.stackSp.toNat) (aligned : s.stackSp.toNat % 8 = 0) (d : Near s data)
    (ng : s.stackSp.toNat ≤ program.toNat ∧ program.toNat + 32 ≤ 2 ^ 64) : ∃ t, sell arr data program s = .ok () t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have g := r.ground
  have top := g.top
  obtain ⟨t, run, sp⟩ := curve_goes c.curve (g.acc 1 (by decide)) (by omega) top aligned ng
  obtain ⟨-, us, -⟩ := curve_ok run (by omega)
  have up : ∀ y : UInt64, ACC_MEM_LO.toNat ≤ y.toNat → t.mem y = s.mem y := fun y h => us.mem y (by omega)
  have m : Moved P False s t := ⟨left run, us.low, fun y h _ => up y h⟩
  have lt : Listed P arr t := l.keep us.low fun y h _ => us.mem y h
  have rt := r.next m
  have nt := n.keep g up
  have d1 : t.readU64 (data + 1) = s.readU64 (data + 1) := us.word d (by decide)
  have d9 : t.readU64 (data + 9) = s.readU64 (data + 9) := us.word d (by decide)
  rw [← d1, ← d9] at nt
  have ph : t.readU8 (P 1 + 88 + Crv.phase) = phaseOpen := (m.dbyte g 1 Crv.phase (by decide) (by decide)).trans c.opened
  have k2 : readPubkey t (P 2 + 8) = readPubkey t (P 1 + 88 + Crv.shareMint) :=
    (m.name g 2 (by decide)).trans (c.shares.trans (m.dkey g 1 Crv.shareMint (by decide) (by decide)).symm)
  have k5 : readPubkey t (P 5 + 8) = readPubkey t (P 1 + 88 + Crv.escrow) :=
    (m.name g 5 (by decide)).trans (c.escrow.trans (m.dkey g 1 Crv.escrow (by decide) (by decide)).symm)
  have k7 : readPubkey t (P 7 + 8) = readPubkey t (P 1 + 88 + Crv.feeEscrow) :=
    (m.name g 7 (by decide)).trans (c.fees.trans (m.dkey g 1 Crv.feeEscrow (by decide) (by decide)).symm)
  have source := burn_source_go rt.sound.shares (by rw [m.name g 0 (by decide)]; exact c.seller.1) (by rw [m.name g 0 (by decide)]; exact c.seller.2)
  have pt : PaidTo t (P 6) (P 4) (P 1) program owner := {
    usable := by rw [m.name g 4 (by decide)]; exact usable_moved (by decide) c.paid.usable m g (by decide)
    delegate := (m.dhalf g 6 72 (by decide) (by decide)).trans c.paid.delegate
    close := (m.dhalf g 6 129 (by decide) (by decide)).trans c.paid.close
    curve := by rw [m.name g 1 (by decide)]; exact c.paid.curve
    program := by rw [us.key ng.1 ng.2]; exact c.paid.program
    system := c.paid.system
    burned := c.paid.burned
    itself := by rw [m.name g 6 (by decide)]; exact c.paid.itself }
  have enough : (decide (t.readU64 (data + 1) > 0) && decide (t.readU64 (data + 1) ≤ t.readU64 (P 2 + 88 + 36))) = true := by
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true (UInt64.lt_iff_toNat_lt.mpr nt.some), decide_eq_true (UInt64.le_iff_toNat_le.mpr nt.supplied)⟩
  obtain ⟨z, rest⟩ := money_goes (data := data) rt lt nt (by omega)
  refine ⟨z, ?_⟩
  rw [sell_split, after (trade_goes c l r.sound.token), after (load_byte data 17 s), after (a := ()) (require_ok.mpr ⟨decide_eq_true flags, rfl⟩),
    after (l.get (i := 1) (by decide)), after run, after (load_byte (P 1 + 88) Crv.phase t), after (a := ()) (require_ok.mpr ⟨beq_iff_eq.mpr ph, rfl⟩),
    after (tokens_go lt k2 k5 k7), after (load_word data 1 t), after (lt.get (i := 2) (by decide)),
    after (show supply (P 2) t = .ok (t.readU64 (P 2 + 88 + 36)) t from rfl), after (a := ()) (require_ok.mpr ⟨enough, rfl⟩), after (lt.get (i := 3) (by decide)), after source,
    after (show keyAt arr 4 t = .ok (P 4 + 8) t from (after (lt.get (i := 4) (by decide))).trans rfl), after (lt.get (i := 6) (by decide)),
    after (show userAccount (P 6) (P 4 + 8) (AccountView.keyPtr (P 1)) program t = _ from payout_go pt), after (load_word (P 1 + 88) Crv.reserve t)]
  exact rest

end PerpUpG0004.CurveSells
