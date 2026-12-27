/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Where a redemption in a resolved market ends: the supply of the share mint and the pool's capital in Core.
-/
import PerpUpG0004.LpExecuted
import PerpUpG0004.LpPayees

set_option autoImplicit false

namespace PerpUpG0004.LpResolved

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls PerpUpG0004.LpFeesSettled PerpUpG0004.LpCohortCalls PerpUpG0004.LpCohortStages
open PerpUpG0004.LpPassing PerpUpG0004.LpTerminal
open PerpUpG0004.LpCollected (role)
open PerpUpG0004.LpBank (nameOf)
open PerpUpG0004.LpPayees (Tied Plan sweeping)
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Housed Same Spaced Lengths Slots housed_slots)

theorem twice (a b : UInt64) : a - (a - b) = b := UInt64.toNat_inj.mp (by
  have := a.toNat_lt; have := b.toNat_lt
  rw [UInt64.toNat_sub, UInt64.toNat_sub]; omega)

/-- The supply that the share mint, account 2, records. -/
def sharesOf (s : SvmState) (arr : UInt64) : UInt64 := s.readU64 (role s arr 2 + 88 + mintSupply)

/-- **The end of `RedeemResolved`.** The supply of the share mint is that of the entry minus the shares that the instruction's data names,
    modulo 2^64. The pool's capital in Core is what the fee settlement left (`g.values`) less exactly the payment, which was at
    most that capital. The differences are those of 64-bit words; so the supply is lower as a number only if it was at least the shares.

    The premises are those of `terminal_pass`, that the plan `g` is the one of this run (`Tied`), and that the share mint and the
    portfolio have other keys than the accounts that the calls may write besides them. -/
theorem resolved_ends {arr data program : UInt64} {s t : SvmState} {room : UInt64 → Nat} (i : Input s arr 16)
    (stack : 8192 ≤ s.stackSp.toNat) (run : redeemResolved arr data program s = .ok () t) (spaced : Spaced room s arr 16)
    (lens : Lengths room s arr 16) (kp : KeyApart s arr 1 [2, 3, 4, 7, 9, 14, 15]) (km : KeyApart s arr 3 [4, 7, 9])
    (kf : KeyApart s arr 4 [3, 7, 9]) (ks : KeyApart s arr 2 [1, 3, 4, 7, 9, 14, 15]) (ka : KeyApart s arr 4 [2, 14])
    {g : Plan} (tied : Tied s arr data program g) :
    (role t arr 2 = role s arr 2 ∧ role t arr 4 = role s arr 4) ∧ sharesOf t arr = sharesOf s arr - s.readU64 (data + 1) ∧
      g.pay ≤ capitalOf g.values (role s arr 4) ∧ capitalOf t (role s arr 4) = capitalOf g.values (role s arr 4) - g.pay := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  obtain ⟨ib, eb⟩ := behind i (by decide)
  have e0 : role s (arr + 8) 0 = role s arr 1 := eb 0 (by decide)
  have sl (j : UInt64) (l : j.toNat < 16) : Slots s arr 16 (role s arr j) := ⟨j, l, rfl⟩
  have slots (j : UInt64) (l : j.toNat < 13) : Slots s arr 16 (role s (arr + 8) j) := by
    rw [eb j l]; exact sl _ (by rw [show (j + 1).toNat = j.toNat + 1 from plus (n := 1) (by simp; omega)]; omega)
  have sub {js : List UInt64} (l : ∀ j ∈ js, j.toNat < 16) : ∀ y, Opens s arr 1 js y → Slots s arr 16 y := by
    rintro y (rfl | ⟨j, m, rfl⟩)
    · exact sl 1 (by decide)
    · exact sl j (l j m)
  have wr (j : UInt64) (m : j ∈ [(3 : UInt64), 4, 7, 9]) : Opens s arr 1 [3, 4, 7, 9] (role s arr j) := .inr ⟨j, m, rfl⟩
  obtain ⟨kp', -, -⟩ := keys_behind i (by decide) (fun j m => kp j (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢
    rcases m with rfl | rfl | rfl | rfl <;> simp)) km kf
  unfold redeemResolved at run
  obtain ⟨p, z1, ck, a1⟩ := bind_ok.mp run
  obtain ⟨_, z2, cl, a2⟩ := bind_ok.mp a1
  obtain ⟨_, z3, sf, a3⟩ := bind_ok.mp a2
  have g3 := swept_goes i stack ck cl sf spaced lens (fun j m => kp j (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢
    rcases m with rfl | rfl | rfl | rfl <;> simp)) km kf
  obtain ⟨rfl, u, -, isPool, -, tok, -⟩ := redeemer_ok i ck (by omega)
  have a4 := past_acc a3
  obtain ⟨_, _, ms, a5⟩ := bind_ok.mp a4
  obtain rfl := (reads ms).symm
  have swept : sweeping arr data program s = .ok () z3 := by
    obtain ⟨_, _, sw, rest⟩ := bind_ok.mp a4
    have e1 := reads sw
    rw [e1] at sw rest
    exact bind_ok.mpr ⟨_, _, ck, bind_ok.mpr ⟨_, _, cl, bind_ok.mpr ⟨_, _, sf, bind_ok.mpr ⟨_, _, acc_ok.mpr ⟨rfl, rfl⟩,
      bind_ok.mpr ⟨_, _, sw, require_ok.mpr ⟨(past_require rest).1, rfl⟩⟩⟩⟩⟩⟩
  have a6 := (past_require a5).2
  obtain ⟨v, z4, al, a7⟩ := bind_ok.mp a6
  have q3 := g3.ran.room; have q3' := g3.ran.low
  obtain ⟨ev, sv, us⟩ := alloc_ok al (by decide) (by change 72 ≤ _; omega)
  have n72 : PoolVal.block.toNat = 72 := rfl
  have g4 := g3.trans (.uses us (setting_ok al) g3.lets.housed (by omega) (by rw [e0]; exact i.acc 1 (by decide))) (sub (small rfl))
  have q4 := g4.ran.room; have q4' := g4.ran.low
  obtain ⟨_, z5, rv, a8⟩ := bind_ok.mp a7
  have vals := values_ok rv (by omega) (by
    rw [show acct z4 (arr + 8) Blk.portfolio = role s (arr + 8) 3 from ib.same g4.ran 3 (by decide)]; exact ib.acc 3 (by decide))
  have g5 := goes_below g4 vals.wrote (setting_ok rv) (by omega) top (by rw [e0]; exact sl 1 (by decide)) (sub (small rfl))
  have q5 := g5.ran.room; have q5' := g5.ran.low
  have at5 (j : UInt64) (l : j.toNat < 16) : z5.readU64 (arr + 8 * j) = role s arr j := i.same g5.ran j l
  obtain ⟨pay, _, tp, b1⟩ := bind_ok.mp a8
  obtain rfl := (reads tp).symm
  have b2 := past_acc b1
  rw [at5 0 (by decide)] at b2
  have b3 := past_acc b2
  rw [at5 15 (by decide)] at b3
  have b4 := past_acc b3
  rw [at5 2 (by decide)] at b4
  have b5 := past_acc b4
  obtain ⟨good, _, us', b6⟩ := bind_ok.mp b5
  obtain ⟨eu, ok⟩ := usable_ok us'
  rw [eu] at b6
  obtain ⟨yes, b7⟩ := past_require b6
  have b8 := past_load b7
  have b9 := past_acc b8
  have c1 := past_acc b9
  rw [at5 14 (by decide)] at c1
  obtain ⟨_, z6, bn, c2⟩ := bind_ok.mp c1
  have c3 := past_load c2
  obtain ⟨_, _, sp, c4⟩ := bind_ok.mp c3
  obtain rfl := (reads sp).symm
  obtain ⟨burned, c5⟩ := past_require c4
  have order := burn_sent bn (by omega) (by omega) (i.acc 14 (by decide)) (i.acc 2 (by decide)) (i.acc 0 (by decide))
  have wide : ∀ y, Opens s arr 1 [3, 4, 7, 9] y → Opens s arr 1 [2, 3, 4, 7, 9, 14, 15] y := by
    rintro y (rfl | ⟨j, m, rfl⟩)
    · exact .inl rfl
    · exact .inr ⟨j, by 
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl | rfl <;> simp, rfl⟩
  have g5' : Goes _ room (Slots s arr 16) (Opens s arr 1 [2, 3, 4, 7, 9, 14, 15]) (role s (arr + 8) 0) s z5 :=
    ⟨g5.ran, g5.lets.more wide, g5.head, g5.words⟩
  have wr' (j : UInt64) (m : j ∈ [(2 : UInt64), 3, 4, 7, 9, 14, 15]) : Opens s arr 1 [2, 3, 4, 7, 9, 14, 15] (role s arr j) :=
    .inr ⟨j, m, rfl⟩
  have g6 := sent_from g5' order (by rw [e0]; exact sl 1 (by decide)) (by
      simp only [burns, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨sl 14 (by decide), sl 2 (by decide), sl 0 (by decide)⟩) (by
      simp only [burns, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨fun _ => wr' 14 (by simp), fun _ => wr' 2 (by simp), fun n => absurd rfl n⟩) (sub (small rfl)) (by
      simp only [burns, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      rw [e0]
      exact ⟨fun _ => kp 14 (by simp), fun _ => kp 2 (by simp), fun n => absurd rfl n⟩)
  have q6 := g6.ran.room
  have ax (j : UInt64) (l : j.toNat < 16) : Account (role s arr j) := i.acc j l
  have beside (x : UInt64) (l : x.toNat < 16) : ∀ y, Slots s arr 16 y → CallFrame.Beside room y (role s arr x) :=
    fun y ⟨j, lj, e⟩ => e ▸ spaced j x lj l
  have values : g.values = z3 := by
    have e := tied.reached.symm.trans swept
    simpa using e
  have read_ : g.at_ = v ∧ g.read = z5 := by
    have e := tied.read_
    rw [values] at e
    have e' : LpCohortSettled.valuing (arr + 8) z3 = .ok v z5 := bind_ok.mpr ⟨_, _, al, bind_ok.mpr ⟨_, _, rv, rfl⟩⟩
    have q := e.symm.trans e'
    simpa using q
  have paid : g.pay = pay := by
    have e := tied.pay_
    rw [read_.1, read_.2] at e
    have q := e.symm.trans tp
    simpa using q
  have shares : z5.readU64 (data + 1) = s.readU64 (data + 1) := by rw [← read_.2]; exact tied.shares_
  -- the share mint until the burn
  have mint4 : Same (role s arr 2) s z4 := g4.lets.spares _ (ax 2 (by decide)) (beside 2 (by decide)) fun _ y m => by
    rcases m with rfl | ⟨j, m, rfl⟩
    · exact ks 1 (by simp)
    · exact ks j (by simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢; rcases m with rfl | rfl | rfl | rfl <;> simp)
  have small8 : (8 : UInt64).toNat = 8 := rfl
  have acct4 (j : UInt64) (l : j.toNat < 13) : acct z4 (arr + 8) j = role s arr (j + 1) := (ib.same g4.ran j l).trans (eb j l)
  have ord := LpExecuted.ordinary_ok rv (by omega)
  rw [show acct z4 (arr + 8) Blk.shareMint = role s arr 2 from acct4 1 (by decide), mint4.word (ax 2 (by decide)) (by decide)] at ord
  have cap := vals.capital
  rw [show acct z4 (arr + 8) Blk.portfolio = role s arr 4 from acct4 3 (by decide)] at cap
  have top5 : z5.stackSp = v := vals.wrote.sp.trans sv
  have kept (o : UInt64) (l : o.toNat ≤ 64) : z6.readU64 (v + o) = z5.readU64 (v + o) := by
    have e : (v + o).toNat = v.toNat + o.toNat := plus (by omega)
    exact order.ran.r64 (by rw [top5]; omega) (by omega)
  have lost := eq_of_beq burned
  rw [kept _ (by decide), ord, (load64_ok.mp sp).1, shares] at lost
  -- the pool's capital until the payment
  have mem4 (o : UInt64) (l : o.toNat ≤ 4096) : z4.readU64 (role s arr 4 + 88 + o) = z3.readU64 (role s arr 4 + 88 + o) := by
    have f := field_high (ax 4 (by decide)) l
    exact us.r64 (by have := g3.ran.low; omega) (by omega)
  let W : UInt64 → Prop := fun y => y = role s arr 14 ∨ y = role s arr 2
  have burnt : LpCreated.Lets room (Slots s arr 16) W z5 z6 := .sent order g5.lets.housed (by
      simp only [burns, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨sl 14 (by decide), sl 2 (by decide), sl 0 (by decide)⟩) (by
      simp only [burns, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨fun _ => .inl rfl, fun _ => .inr rfl, fun n => absurd rfl n⟩)
  have name5 (j : UInt64) (l : j.toNat < 16) := g5.lets.names _ (sl j l)
  have port6 : Same (role s arr 4) z5 z6 := burnt.spares _ (ax 4 (by decide)) (beside 4 (by decide)) fun _ y m => by
    rcases m with rfl | rfl
    · rw [name5 4 (by decide), name5 14 (by decide)]; exact ka 14 (by simp)
    · rw [name5 4 (by decide), name5 2 (by decide)]; exact ka 2 (by simp)
  have stay (o : UInt64) (l : o.toNat ≤ 4096) : z5.readU64 (role s arr 4 + 88 + o) = z4.readU64 (role s arr 4 + 88 + o) := by
    have f := field_high (ax 4 (by decide)) l
    exact vals.wrote.r64 (by omega) (by omega)
  have cap6 : capitalOf z6 (role s arr 4) = capitalOf z3 (role s arr 4) :=
    (port6.word (ax 4 (by decide)) (by decide)).trans ((stay _ (by decide)).trans (mem4 _ (by decide)))
  rw [show capitalOf z4 (role s arr 4) = capitalOf z3 (role s arr 4) from mem4 _ (by decide)] at cap
  -- the payment
  have name6 (j : UInt64) (l : j.toNat < 16) := g6.lets.names _ (sl j l)
  have acct6 (j : UInt64) (l : j.toNat < 13) : acct z6 (arr + 8) j = role s arr (j + 1) := (ib.same g6.ran j l).trans (eb j l)
  have six (j : UInt64) (l : j.toNat < 13) : Slots s arr 16 (acct z6 (arr + 8) j) := by
    exact (show acct z6 (arr + 8) j = role s (arr + 8) j from ib.same g6.ran j l) ▸ slots j l
  have b6 : Block z6 (arr + 8) := block_of (ib.keep g6.ran)
  let X : UInt64 → Prop := fun y => y = role s arr 4 ∨ y = role s arr 9 ∨ y = role s arr 15
  have p6 : acct z6 (arr + 8) Blk.pool = role s arr 1 := acct6 0 (by decide)
  have f6 : acct z6 (arr + 8) Blk.portfolio = role s arr 4 := acct6 3 (by decide)
  have v6 : acct z6 (arr + 8) Blk.vault = role s arr 9 := acct6 8 (by decide)
  have g7 : Goes 776 room (Slots s arr 16) X (acct z6 (arr + 8) Blk.pool) z6 t :=
    withdraw_goes b6 c5 (by omega) g6.lets.housed (fun j m => six j (used_small j m)) (sl 15 (by decide)) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      rw [f6, v6]; exact ⟨.inl rfl, .inr (.inl rfl)⟩) (.inr (.inr rfl)) (by
      intro j m
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · show readPubkey z6 (acct z6 (arr + 8) Blk.pool + 8) ≠ readPubkey z6 (acct z6 (arr + 8) Blk.portfolio + 8)
        rw [p6, f6, name6 1 (by decide), name6 4 (by decide)]; exact kp 4 (by simp)
      · show readPubkey z6 (acct z6 (arr + 8) Blk.pool + 8) ≠ readPubkey z6 (acct z6 (arr + 8) Blk.vault + 8)
        rw [p6, v6, name6 1 (by decide), name6 9 (by decide)]; exact kp 9 (by simp)) (by
      rw [p6, name6 1 (by decide), name6 15 (by decide)]; exact kp 15 (by simp))
  have mint7 : Same (role s arr 2) z6 t := g7.lets.spares _ (ax 2 (by decide)) (beside 2 (by decide)) fun _ y m => by
    rcases m with rfl | rfl | rfl
    · rw [name6 2 (by decide), name6 4 (by decide)]; exact ks 4 (by simp)
    · rw [name6 2 (by decide), name6 9 (by decide)]; exact ks 9 (by simp)
    · rw [name6 2 (by decide), name6 15 (by decide)]; exact ks 15 (by simp)
  have ran := g6.ran.trans g7.ran
  have at7 (j : UInt64) (l : j.toNat < 16) : role t arr j = role s arr j := i.same ran j l
  refine ⟨⟨at7 2 (by decide), at7 4 (by decide)⟩, ?_, ?_⟩
  · unfold sharesOf
    rw [at7 2 (by decide), mint7.word (ax 2 (by decide)) (by decide), ← lost]
    exact (twice ..).symm
  · rw [values, paid]
    rcases (withdraw_checked b6 (ax 15 (by decide)) (by omega)).2 _ _ c5 with ⟨zero, same⟩ | ⟨-, w⟩
    · rw [zero, same, cap6]
      exact ⟨UInt64.le_iff_toNat_le.mpr (Nat.zero_le _), (UInt64.sub_zero _).symm⟩
    · have least := w.least; have left := w.capital
      rw [kept _ (by decide), cap] at least left
      rw [f6] at left
      exact ⟨least, left⟩

end PerpUpG0004.LpResolved
