/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  `ExecuteLpRequest` for a request to deposit passes by the locked shares. An accepted run ends in one of two ways. Either it gives
  the amount back, because the market is not open, the request is too old or the amount buys no share; or it settles the fees, moves
  the cost of the shares into the capital of the pool and mints the shares. What an account of the owner cannot take stays owed, and
  the request becomes a receipt; otherwise it is closed. No branch writes the count of locked shares, the epoch or the unpaid
  amount, and none orders a change to a lot, a record or the release escrow, which are not among the accounts by their roles. That
  none of the nine accounts that an order may write has the key of the release escrow is derived in the history
  (`LpHistory.passing_quiet`). So the ledger needs no step of its own for this instruction.
-/
import PerpUpG0004.LpTerminal
import PerpUpG0004.LpExecuted

set_option autoImplicit false

namespace PerpUpG0004.LpDeposited

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls PerpUpG0004.LpFeesSettled PerpUpG0004.LpCohortCalls PerpUpG0004.LpCohortStages
open PerpUpG0004.LpRedeemSteps PerpUpG0004.LpRequestSteps PerpUpG0004.LpPassing PerpUpG0004.LpCancelled PerpUpG0004.LpTerminal
open PerpUpG0004.LpCollected (role)
open PerpUpG0004.LpCreated (Lets)
open PerpUpG0004.LpBank (nameOf)
open PerpUpG0004.LpExecuted (valued priced_split)
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Housed Same Spaced Lengths Slots housed_slots)

/-- An account of the owner that the run may write: at the entry it belongs to the Token program and its authority is the owner, or
    its key is that of market, portfolio, fee escrow or vault. -/
def Payable (s : SvmState) (arr j : UInt64) : Prop :=
  Purse s (role s arr j) (nameOf s arr 15) ∨ ∃ k ∈ [(3 : UInt64), 4, 7, 9], nameOf s arr j = nameOf s arr k

instance (s : SvmState) (arr j : UInt64) : Decidable (Payable s arr j) := by unfold Payable; infer_instance

/-- The accounts that the orders of the run may write: share mint, market, portfolio, fee escrow, vault and the two escrows, and
    each of the owner's two token accounts that is `Payable`. -/
def written (s : SvmState) (arr : UInt64) : List UInt64 :=
  [2, 3, 4, 7, 9, 18, 19] ++ [(16 : UInt64), 17].filter fun j => decide (Payable s arr j)

theorem written_of {s : SvmState} {arr j : UInt64} (m : j ∈ written s arr) :
    j ∈ [(2 : UInt64), 3, 4, 7, 9, 18, 19] ∨ (j = 16 ∨ j = 17) ∧ Payable s arr j := by
  refine (List.mem_append.mp m).imp id fun m => ?_
  obtain ⟨m, q⟩ := List.mem_filter.mp m
  exact ⟨by simpa using m, of_decide_eq_true q⟩

theorem written_among {s : SvmState} {arr j : UInt64} (m : j ∈ written s arr) : j ∈ [(2 : UInt64), 3, 4, 7, 9, 16, 17, 18, 19] := by
  rcases written_of m with m | ⟨rfl | rfl, -⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · simp
  · simp

theorem written_to {s : SvmState} {arr j : UInt64} (m : j = 16 ∨ j = 17) (q : Payable s arr j) : j ∈ written s arr :=
  List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨by simpa using m, decide_eq_true q⟩))

section
variable {k : Nat} {room : UInt64 → Nat} {arr way r v clock : UInt64} {s z t : SvmState}

/-- What the run has kept up to `z`: the stretch may have written the pool and the accounts `js`, the request is as it was, and the
    words at `way` stand. -/
structure Front (k : Nat) (room : UInt64 → Nat) (s : SvmState) (arr way : UInt64) (js : List UInt64) (z : SvmState) : Prop where
  goes : Goes k room (Slots s arr 21) (Opens s arr 1 js) (role s arr 1) s z
  words : Words z way (role s arr 1) (role s arr 15) (role s arr 14) (role s arr 20)
  asks : Same (role s arr 14) s z

/-- The premises about the entry: a request to deposit, its place in the list instead of a lot, and the keys. -/
structure Asked (room : UInt64 → Nat) (s : SvmState) (arr : UInt64) : Prop where
  input : Input s arr 21
  spaced : Spaced room s arr 21
  lens : Lengths room s arr 21
  kind : s.readU8 (role s arr 14 + 88 + Req.kind) = 0
  mark : s.readU64 (role s arr 14 + 88) = requestMagic
  two : role s arr 14 ≠ role s arr 1
  alone : role s arr 20 = role s arr 14
  pool : KeyApart s arr 1 [2, 3, 4, 7, 9, 16, 17, 18, 19]
  market : KeyApart s arr 3 [4, 7, 9]
  portfolio : KeyApart s arr 4 [3, 7, 9]
  request : KeyApart s arr 14 [1, 2, 3, 4, 7, 9, 16, 17, 18, 19]

/-- What the end of the request leaves. -/
def Ends (s t : SvmState) (arr : UInt64) : Prop :=
  (Shut t (role s arr 14) ∨ Receipt t (role s arr 14)) ∧ Passes s t arr 21 1 [14] (written s arr)

theorem slot (j : UInt64) (l : j.toNat < 21) : Slots s arr 21 (role s arr j) := ⟨j, l, rfl⟩

theorem written_small : ∀ j ∈ written s arr, j.toNat < 21 := fun _ m => small rfl _ (written_among m)

/-- The four accounts of the first stage are on the list. -/
theorem written_first {j : UInt64} (m : j ∈ [(3 : UInt64), 4, 7, 9]) : j ∈ written s arr := by
  refine List.mem_append.mpr (.inl ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢
  rcases m with rfl | rfl | rfl | rfl <;> simp

theorem Asked.ends (a : Asked room s arr) (h : (Shut t (role s arr 14) ∨ Receipt t (role s arr 14)) ∧
    (role s arr 20 ≠ role s arr 14 → Shut t (role s arr 20)) ∧ Passes s t arr 21 1 [14, 20] (written s arr)) : Ends s t arr :=
  ⟨h.1, h.2.2.head, h.2.2.words, fun j l x y => h.2.2.spares j l x fun _ m => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact y _ (.head _)
    · unfold nameOf; rw [a.alone]; exact y 14 (.head _),
    fun U j l x => h.2.2.plain U j l fun k m => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · exact x _ (.head _)
      · rw [a.alone]; exact x 14 (.head _)⟩

theorem Front.wide (f : Front k room s arr way [] z) : Front k room s arr way [3, 4, 7, 9] z :=
  ⟨⟨f.goes.ran, f.goes.lets.more fun _ => Or.imp id fun ⟨_, m, _⟩ => absurd m List.not_mem_nil, f.goes.head, f.goes.words⟩,
    f.words, f.asks⟩

/-- The front as the shared lemmas about the end of a request want it. -/
theorem Front.whole (f : Front k room s arr way [3, 4, 7, 9] z) :
    Goes k room (Slots s arr 21) (Opens s arr 1 (14 :: written s arr)) (role s arr 1) s z :=
  ⟨f.goes.ran, f.goes.lets.more fun _ => Or.imp id fun ⟨j, m, e⟩ => ⟨j, .tail _ (written_first m), e⟩, f.goes.head, f.goes.words⟩

theorem Front.marked (f : Front k room s arr way [3, 4, 7, 9] z) (a : Asked room s arr) :
    z.readU64 (role s arr 14 + 88) = requestMagic := by
  have r := f.asks.word (a.input.acc 14 (by decide)) (o := 0) (by decide)
  rw [UInt64.add_zero] at r
  exact r.trans a.mark

theorem Front.kind (f : Front k room s arr way [3, 4, 7, 9] z) (a : Asked room s arr) :
    z.readU8 (role s arr 14 + 88 + Req.kind) = 0 :=
  (LpCollected.byte_at f.asks (a.input.acc 14 (by decide)) (by decide)).trans a.kind

/-- An account of the owner that is usable at `z` was `Payable` at the entry. -/
theorem Front.payable (f : Front k room s arr way [3, 4, 7, 9] z) (a : Asked room s arr) {j : UInt64} (m : j = 16 ∨ j = 17)
    (own : Purse z (role s arr j) (nameOf s arr 15)) : Payable s arr j :=
  owned_before a.input a.spaced (by rcases m with rfl | rfl <;> decide) f.goes
    (a.pool j (by rcases m with rfl | rfl <;> simp)).symm own

/-- **The return.** The whole amount goes back out of the deposit escrow, or it stays owed. -/
theorem returned_ends (a : Asked room s arr) (f : Front k room s arr way [3, 4, 7, 9] z) (stack : 528 ≤ z.stackSp.toNat)
    (run : returnAsset arr way (role s arr 14 + 88) z = .ok () t) : Ends s t arr := by
  have i := a.input
  have at' (j : UInt64) (l : j.toNat < 21) : z.readU64 (arr + 8 * j) = role s arr j := i.same f.goes.ran j l
  unfold returnAsset at run
  have h1 := past_byte run
  rw [f.kind a, ite_eq_left (by decide)] at h1
  have h2 := past_acc h1
  have h3 := past_acc h2
  have h4 := past_acc h3
  rw [at' 18 (by decide), at' 16 (by decide), at' 10 (by decide)] at h4
  refine a.ends (back_passes i a.spaced (by decide) (x := 14) (o := 15) (l := 20) (e := 18) (d := 16) (m := 10) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) written_small f.whole f.words (f.marked a) h4 stack a.two
    (fun n => absurd a.alone n) (fun j m => a.pool j ?_) (fun j m => a.request j ?_) fun own =>
      ⟨by simp [written], written_to (.inl rfl) (f.payable a (.inl rfl) own)⟩) <;>
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> simp
/-- The checks of a price change nothing. -/
theorem checks_past {x : UInt64 × UInt8} (run : (do
      let e ← dataAt arr 5
      let kind ← loadU8 r Req.kind
      SolanaM.require (priceQualifies (← loadU64 e Price.postedSlot) (← loadU64 e Price.publishTime) (← loadU64 r Req.requestSlot)
        (← loadU64 r Req.requestTime)) errNoRound
      checkValuation (arr + 8) clock 0 true
      if kind == 0 then SolanaM.require (!(← overdue (← acc arr 3) (← loadU64 clock 0))) errDepositStale
      refreshPool (arr + 8) 0
      settleFees (arr + 8) (← dataAt arr 1)
      return (v, kind)) z = .ok x t) (kind : z.readU8 (r + Req.kind) = 0) : (do
      refreshPool (arr + 8) 0
      settleFees (arr + 8) (← dataAt arr 1)
      return (v, (0 : UInt8))) z = .ok x t := by
  obtain ⟨_, _, l1, a2⟩ := bind_ok.mp run
  obtain rfl := (reads l1).symm
  have a3 := past_byte a2
  rw [kind] at a3
  have a4 := past_load a3
  have a5 := past_load a4
  have a6 := past_load a5
  have a7 := past_load a6
  have a8 := (past_require a7).2
  clear a2 a3 a4 a5 a6 a7 run
  obtain ⟨_, _, cv, a9⟩ := bind_ok.mp a8
  obtain rfl := (reads cv).symm
  split at a9
  · have b1 := past_acc a9
    have b2 := past_load b1
    obtain ⟨_, _, od, b3⟩ := bind_ok.mp b2
    obtain rfl := (reads od).symm
    exact (past_require b3).2
  · rename_i no
    exact absurd rfl no

/-- The first stage: refresh and fee settlement, behind the checks of the price. It keeps the request and leaves place for the
    values between the stack and the words at `way`. -/
theorem valued_front {x : UInt64 × UInt8} {e : SvmState} (a : Asked room s arr) (f : Front k room s arr way [] e)
    (stack : 3672 ≤ e.stackSp.toNat) (run : valued arr (role s arr 14 + 88) clock e = .ok x z) :
    x.2 = 0 ∧ Front (k + 72 + 3504) room s arr way [3, 4, 7, 9] z ∧ x.1.toNat + 72 ≤ e.stackSp.toNat := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have i := a.input
  have h1 := i.low; have h2 := i.high
  have w0 := f.words.low; have w1 := f.words.high
  have sub : ∀ y, Opens s arr 1 [3, 4, 7, 9] y → Slots s arr 21 y := by
    rintro y (rfl | ⟨j, m, rfl⟩)
    · exact slot 1 (by decide)
    · exact slot j (written_small (s := s) (arr := arr) j (written_first m))
  obtain ⟨ib, eb⟩ := behind i (by decide)
  have e0 : role s (arr + 8) 0 = role s arr 1 := eb 0 (by decide)
  have same14 : e.readU8 (role s arr 14 + 88 + Req.kind) = 0 :=
    (LpCollected.byte_at f.asks (i.acc 14 (by decide)) (by decide)).trans a.kind
  obtain ⟨v, z0, al, a1⟩ := bind_ok.mp run
  obtain ⟨ev, sv, us⟩ := alloc_ok al (by decide) (by change 72 ≤ _; omega)
  have n72 : PoolVal.block.toNat = 72 := rfl
  rw [n72] at ev us
  have q0 := us.room
  have g0 : Goes 72 room (Slots s arr 21) (Opens s arr 1 [3, 4, 7, 9]) (role s arr 1) e z0 :=
    .uses us (setting_ok al) f.goes.lets.housed (by omega) (i.acc 1 (by decide))
  have g1 := f.wide.goes.trans g0 sub
  have at' (j : UInt64) (l : j.toNat < 21) : z0.readU64 (arr + 8 * j) = role s arr j := i.same g1.ran j l
  have k0 : z0.readU8 (role s arr 14 + 88 + Req.kind) = 0 := by
    rw [us.byte (near (i.acc 14 (by decide)) (by omega)).2 (by decide)]; exact same14
  have rest := checks_past a1 k0
  obtain ⟨_, z1, rf, b1⟩ := bind_ok.mp rest
  obtain ⟨_, op⟩ := refreshPool_runs (block_of (ib.keep g1.ran)) (by omega)
  have o := op.2 _ _ rf
  obtain ⟨_, _, da, b2⟩ := bind_ok.mp b1
  obtain ⟨rfl, q3⟩ := LpRuns.dataAt_ok da
  obtain rfl := q3.symm
  rw [i.same (g1.ran.trans o.ran) 1 (by decide)] at b2
  obtain ⟨_, z2, sf, b3⟩ := bind_ok.mp b2
  obtain ⟨rfl, rfl⟩ := pure_ok.mp b3
  obtain ⟨kp, km, kf⟩ := keys_behind i (by decide) (fun j m => a.pool j (written_among (written_first (s := s) (arr := arr) m)))
    a.market a.portfolio
  have wr (j : UInt64) (m : j ∈ [(3 : UInt64), 4, 7, 9]) : Opens s arr 1 [3, 4, 7, 9] (role s arr j) := .inr ⟨j, m, rfl⟩
  change settleFees (arr + 8) (role s arr 1 + 88) z1 = _ at sf
  rw [← e0] at g1 sf
  obtain ⟨g3, r3⟩ := settled_from ib g1 (fun j l => by
      rw [eb j l]; exact slot _ (by rw [show (j + 1).toNat = j.toNat + 1 from plus (n := 1) (by simp; omega)]; omega))
    (fun j m => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl | rfl
      · rw [e0]; exact .inl rfl
      · rw [eb 2 (by decide)]; exact wr 3 (by simp)
      · rw [eb 3 (by decide)]; exact wr 4 (by simp)
      · rw [eb 6 (by decide)]; exact wr 7 (by simp)
      · rw [eb 8 (by decide)]; exact wr 9 (by simp)) sub o sf (by omega) kp km kf
  rw [e0] at g3
  refine ⟨rfl, ⟨g3, f.words.ran (us.ran.trans r3), ?_⟩, by show UInt64.toNat v + 72 ≤ _; omega⟩
  refine g3.lets.spares _ (i.acc 14 (by decide)) (fun y ⟨j, l, e⟩ => e ▸ a.spaced j 14 l (by decide)) fun _ y m => ?_
  rcases m with rfl | ⟨j, m, rfl⟩
  · exact a.request 1 (by simp)
  · exact a.request j (.tail _ (written_among (written_first (s := s) (arr := arr) m)))

/-- `readValues` writes the place for the values and nothing else. -/
theorem Front.values {e : SvmState} (a : Asked room s arr) (f : Front k room s arr way [3, 4, 7, 9] e)
    (below : v.toNat + 72 ≤ way.toNat) (inside : v.toNat + 72 ≤ s.stackSp.toNat) (run : readValues (arr + 8) v e = .ok () z) :
    Front k room s arr way [3, 4, 7, 9] z := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have i := a.input
  have h1 := i.low; have h2 := i.high
  have w0 := f.words.low; have w1 := f.words.high
  have vals := values_ok run (by omega) (by
    rw [show acct e (arr + 8) Blk.portfolio = role s arr 4 from
      ((behind (i.keep f.goes.ran) (by decide)).2 3 (by decide)).trans (i.same f.goes.ran 4 (by decide))]
    exact i.acc 4 (by decide))
  have wrote := vals.wrote
  have back (q : UInt64) (l : q.toNat ≤ 32) : z.readU64 (way + q) = e.readU64 (way + q) := by
    have e : (way + q).toNat = way.toNat + q.toNat := plus (by omega)
    exact wrote.r64 (by omega) (by omega)
  have goes := goes_below f.goes wrote (setting_ok run) inside (by omega) (slot 1 (by decide)) (by
    rintro y (rfl | ⟨j, m, rfl⟩)
    · exact slot 1 (by decide)
    · exact slot j (written_small (s := s) (arr := arr) j (written_first m)))
  refine ⟨goes, ⟨by rw [wrote.sp]; exact w0, w1, (back _ (by decide)).trans f.words.pool_,
    (back _ (by decide)).trans f.words.owner_, (back _ (by decide)).trans f.words.request_,
    (back _ (by decide)).trans f.words.lot_⟩, fun y m => ?_⟩
  have high : Account (role s arr 14) := i.acc 14 (by decide)
  exact (wrote.mem y (by have := high.1; have := m.1; omega)).trans (f.asks y m)
/-! ### The mint -/

/-- The front from the first write of the end on: the stretch may have written the request too, and its mark stands. -/
structure Late (k : Nat) (room : UInt64 → Nat) (s : SvmState) (arr way : UInt64) (z : SvmState) : Prop where
  goes : Goes k room (Slots s arr 21) (Opens s arr 1 (14 :: written s arr)) (role s arr 1) s z
  words : Words z way (role s arr 1) (role s arr 15) (role s arr 14) (role s arr 20)
  mark : z.readU64 (role s arr 14 + 88) = requestMagic

/-- One order more. Its accounts are of the instruction, and those that it may write are on the list. -/
theorem Late.sent {m : Nat} {o : Order} (a : Asked room s arr) (h : Late k room s arr way z) (sent : Sent m o z t)
    (seats : ∀ x ∈ o.accounts, ∃ j : UInt64, j.toNat < 21 ∧ x.1 = role s arr j ∧ (x.2.1 ≠ 0 → j ∈ written s arr)) :
    Late (k + m) room s arr way t := by
  have nm (j : UInt64) (l : j.toNat < 21) : readPubkey z (role s arr j + 8) = nameOf s arr j := h.goes.lets.names _ (slot j l)
  have mine : ∀ x ∈ o.accounts, Slots s arr 21 x.1 := fun x mx => by
    obtain ⟨j, l, e, -⟩ := seats x mx
    rw [e]; exact slot j l
  have g : Goes m room (Slots s arr 21) (fun y => ∃ j ∈ written s arr, y = role s arr j) (role s arr 1) z t :=
    .sent sent h.goes.lets.housed (slot 1 (by decide)) mine (fun x mx w => by
      obtain ⟨j, -, e, q⟩ := seats x mx
      exact ⟨j, q w, e⟩) fun x mx w => by
      obtain ⟨j, l, e, q⟩ := seats x mx
      rw [e, nm 1 (by decide), nm j l]; exact a.pool j (written_among (q w))
  have wide : Goes m room (Slots s arr 21) (Opens s arr 1 (14 :: written s arr)) (role s arr 1) z t :=
    ⟨g.ran, g.lets.more fun _ ⟨j, m, e⟩ => .inr ⟨j, .tail _ m, e⟩, g.head, g.words⟩
  refine ⟨h.goes.trans wide (ended_slots (by decide) (by decide) written_small), h.words.ran g.ran,
    (Goes.marks g h.goes.lets.housed (slot 14 (by decide)) ?_).trans h.mark⟩
  rintro _ ⟨j, m, rfl⟩
  rw [nm 14 (by decide), nm j (written_small j m)]
  exact a.request j (.tail _ (written_among m))

/-- **The outcome of a priced request to deposit**, from the values at `v` on: the return if they give no share, and otherwise the
    move of the cost into the capital, the mint and the payment of the rest. -/
theorem deposit_ends (a : Asked room s arr) (f : Front k room s arr way [3, 4, 7, 9] z) (stack : 1720 ≤ z.stackSp.toNat)
    (run : executeDeposit arr way (role s arr 14 + 88) v z = .ok () t) : Ends s t arr := by
  have i := a.input
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have at' (j : UInt64) (l : j.toNat < 21) : z.readU64 (arr + 8 * j) = role s arr j := i.same f.goes.ran j l
  have fixed {j : UInt64} (m : j ∈ [(2 : UInt64), 3, 4, 7, 9, 18, 19]) : j ∈ written s arr := List.mem_append.mpr (.inl m)
  unfold executeDeposit at run
  have b1 := past_load run
  have b2 := past_load b1
  have b3 := past_load b2
  have b4 := past_load b3
  have b5 := past_load b4
  have b6 := past_load b5
  dsimp only at b6
  generalize depositShares _ _ _ _ _ _ = minted at b6
  split at b6
  · exact returned_ends a f (by omega) b6
  rename_i some'
  have some'' : minted ≠ 0 := by simpa using some'
  generalize depositCost _ _ _ = cost at b6
  have c1 := past_acc b6
  have c2 := past_acc c1
  have c3 := past_acc c2
  have c4 := past_acc c3
  have c5 := past_balance c4
  have c6 := past_acc c5
  have c7 := past_acc c6
  rw [at' 18 (by decide), at' 17 (by decide), at' 19 (by decide), at' 2 (by decide), at' 16 (by decide), at' 10 (by decide)] at c7
  clear b1 b2 b3 b4 b5 b6 c1 c2 c3 c4 c5 c6 run
  generalize z.readU64 (role s arr 14 + 88 + Req.amount) - cost = rest at c7
  have ours {x : UInt64} {m : Pubkey} (q : Usable z x m (readPubkey z (AccountView.keyPtr (z.readU64 (way + Way.owner))))) :
      Purse z x (nameOf s arr 15) := by
    rw [f.words.owner_] at q
    exact ⟨q.1, q.2.2.2.1.trans (f.goes.lets.names _ (slot 15 (by decide)))⟩
  obtain ⟨owedRest, _, o1, d1⟩ := bind_ok.mp c7
  obtain ⟨q1, -, good1⟩ := owed_ok o1
  rw [q1] at d1
  obtain ⟨owedShares, _, o2, d2⟩ := bind_ok.mp d1
  obtain ⟨q2, -, good2⟩ := owed_ok o2
  rw [q2] at d2
  obtain ⟨_, z1, rec', d3⟩ := bind_ok.mp d2
  obtain ⟨r1, mark1⟩ := record_goes (V := Opens s arr 1 (14 :: written s arr)) rec' f.words.pool_ f.words.request_
    f.goes.lets.housed (slot 1 (by decide)) (slot 14 (by decide)) (.inl rfl) (.inr ⟨14, .head _, rfl⟩) a.two
    (ended_slots (by decide) (by decide) written_small)
  have l1 : Late (k + 0) room s arr way z1 := ⟨f.whole.trans r1 (ended_slots (by decide) (by decide) written_small),
    f.words.ran r1.ran, mark1.trans (f.marked a)⟩
  have s1 := r1.ran.room
  have seat {x : UInt64} {y : SvmState} {n : Nat} (g : Late n room s arr way y) (j : UInt64) (l : j.toNat < 13)
      (e : x = acct y (arr + 8) j) : (j + 1).toNat < 21 ∧ x = role s arr (j + 1) := by
    have e1 : (j + 1).toNat = j.toNat + 1 := plus (n := 1) (by simp; omega)
    exact ⟨by omega, e.trans (((behind (i.keep g.goes.ran) (by decide)).2 j l).trans (i.same g.goes.ran _ (by omega)))⟩
  obtain ⟨_, z2, mv, d4⟩ := bind_ok.mp d3
  have sent1 := (deposit_runs (block_of (behind (i.keep l1.goes.ran) (by decide)).1) (i.acc 18 (by decide)) (by omega)
    fun _ _ _ h => h).2 _ _ mv
  have l2 := l1.sent a sent1 (by
    have p (j : UInt64) (l : j.toNat < 13) := seat l1 j l rfl
    simp only [deposits, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨8, (p 7 (by decide)).1, (p 7 (by decide)).2, fun n => absurd rfl n⟩,
      ⟨4, (p 3 (by decide)).1, (p 3 (by decide)).2, fun _ => fixed (by simp)⟩,
      ⟨1, (p 0 (by decide)).1, (p 0 (by decide)).2, fun n => absurd rfl n⟩, ⟨18, by decide, rfl, fun _ => fixed (by simp)⟩,
      ⟨10, (p 9 (by decide)).1, (p 9 (by decide)).2, fun n => absurd rfl n⟩,
      ⟨9, (p 8 (by decide)).1, (p 8 (by decide)).2, fun _ => fixed (by simp)⟩,
      ⟨11, (p 10 (by decide)).1, (p 10 (by decide)).2, fun n => absurd rfl n⟩⟩)
  have s2 := sent1.ran.room
  have d5 := (past_require (past_balance d4)).2
  obtain ⟨_, _, cp, d6⟩ := bind_ok.mp (past_acc d5)
  obtain rfl := (reads cp).symm
  have d7 := (past_require (past_load d6)).2
  obtain ⟨_, z3, mt, d8⟩ := bind_ok.mp d7
  have target : ∃ j, j ∈ written s arr ∧ (if (owedShares == 0) = true then role s arr 17 else role s arr 19) = role s arr j := by
    split
    · rename_i n
      exact ⟨17, written_to (.inr rfl) (f.payable a (.inr rfl) (ours (good2 fun q => some'' (q ▸ eq_of_beq n)))), rfl⟩
    · exact ⟨19, fixed (by simp), rfl⟩
  obtain ⟨j, mj, ej⟩ := target
  rw [ej] at mt
  have sent2 := (mint_runs (block_of (behind (i.keep l2.goes.ran) (by decide)).1) (i.acc j (written_small j mj)) (by
    rw [(seat l2 1 (by decide) rfl).2]; exact i.acc 2 (by decide)) (by omega)).2 _ _ mt
  have l3 := l2.sent a sent2 (by
    have p (j : UInt64) (l : j.toNat < 13) := seat l2 j l rfl
    simp only [mints, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨2, (p 1 (by decide)).1, (p 1 (by decide)).2, fun _ => fixed (by simp)⟩, ⟨j, written_small j mj, rfl, fun _ => mj⟩,
      ⟨1, (p 0 (by decide)).1, (p 0 (by decide)).2, fun n => absurd rfl n⟩⟩)
  have s3 := sent2.ran.room
  obtain ⟨_, _, sp, d9⟩ := bind_ok.mp d8
  obtain rfl := (reads sp).symm
  have e0 := past_acc (past_require (past_load d9)).2
  have e1 := past_acc e0
  rw [i.same l3.goes.ran 16 (by decide), i.same l3.goes.ran 10 (by decide)] at e1
  refine a.ends (paid_passes i a.spaced (by decide) (x := 14) (o := 15) (l := 20) (e := 18) (d := 16) (m := 10) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) written_small l3.goes l3.words l3.mark e1 (by omega) a.two
    (fun n => absurd a.alone n) (fun j m => a.pool j ?_) (fun j m => a.request j ?_) fun n =>
      ⟨fixed (by simp), written_to (.inl rfl) (f.payable a (.inl rfl) (ours (good1 fun q => n (by rw [q, UInt64.sub_self]))))⟩) <;>
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> simp
end

/-! ### The instruction -/

/-- What the checks leave for the statements about a deposit: `Asked` about the entry, and `Front` behind them. -/
theorem entered {arr program count way clock : UInt64} {priced : Bool} {s e : SvmState} {room : UInt64 → Nat} (i : Input s arr 21)
    (stack : 8192 ≤ s.stackSp.toNat) (op : opened arr program count s = .ok (way, role s arr 14 + 88, clock, priced) e)
    (us : Uses 912 s e) (c : Checked s arr program count) (party : Party e arr way)
    (kind : s.readU8 (role s arr 14 + 88 + Req.kind) = 0) (spaced : Spaced room s arr 21) (lens : Lengths room s arr 21)
    (alone : count ≠ 21 → role s arr 20 = role s arr 14) (kp : KeyApart s arr 1 [2, 3, 4, 7, 9, 16, 17, 18, 19])
    (km : KeyApart s arr 3 [4, 7, 9]) (kf : KeyApart s arr 4 [3, 7, 9])
    (kr : KeyApart s arr 14 [1, 2, 3, 4, 7, 9, 16, 17, 18, 19]) :
    Asked room s arr ∧ Front 912 room s arr way [] e := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have two : role s arr 14 ≠ role s arr 1 := fun q => by
    have x := c.request.size
    rw [q, c.accounts.pool.2.1] at x
    exact absurd x (by decide)
  have a : Asked room s arr := ⟨i, spaced, lens, kind, c.request.mark, two, alone (by
    rw [c.plain fun q => absurd (kind.symm.trans q.1) (by decide)]; decide), kp, km, kf, kr⟩
  have q := us.room; have q' := us.low
  have at' (j : UInt64) (l : j.toNat < 21) : role e arr j = role s arr j := i.same us.ran j l
  have high : Account (role s arr 14) := i.acc 14 (by decide)
  have f : Front 912 room s arr way [] e := ⟨.uses us (setting_ok op) (housed_slots i spaced lens) (by omega) (i.acc 1 (by decide)),
    ⟨party.low, by have := party.high; omega, party.pool.trans (at' 1 (by decide)), party.owner.trans (at' 15 (by decide)),
      party.request.trans (at' 14 (by decide)), party.lot.trans (at' 20 (by decide))⟩,
    fun y m => us.mem y (by have := high.1; have := m.1; omega)⟩
  exact ⟨a, f⟩

/-- **`ExecuteLpRequest` for a request to deposit** ends the request at position 14: it is closed or a receipt. The run writes the
    pool, this request and the accounts `written`, and the pool keeps its count of locked shares, its epoch and its unpaid amount.
    `count` is the number of accounts that the instruction has; with 20 the list repeats the request in the place of the lot, as the
    entry of the program writes it. -/
theorem deposit_passes {arr program count : UInt64} {s t : SvmState} {room : UInt64 → Nat} (i : Input s arr 21)
    (own : Near s program) (stack : 8192 ≤ s.stackSp.toNat) (run : executeLpRequest arr program count s = .ok () t)
    (kind : s.readU8 (role s arr 14 + 88 + Req.kind) = 0) (spaced : Spaced room s arr 21) (lens : Lengths room s arr 21)
    (alone : count ≠ 21 → role s arr 20 = role s arr 14) (kp : KeyApart s arr 1 [2, 3, 4, 7, 9, 16, 17, 18, 19])
    (km : KeyApart s arr 3 [4, 7, 9]) (kf : KeyApart s arr 4 [3, 7, 9])
    (kr : KeyApart s arr 14 [1, 2, 3, 4, 7, 9, 16, 17, 18, 19]) :
    IsPool s (role s arr 1) program ∧ IsRequest s (role s arr 14) (role s arr 1) program ∧ Ends s t arr := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  rw [request_split] at run
  obtain ⟨⟨way, r, clock, priced⟩, e, op, go⟩ := bind_ok.mp run
  obtain ⟨rfl, us, c, party⟩ := opened_ok op i (by omega) own
  obtain ⟨a, f⟩ := entered i stack op us c party kind spaced lens alone kp km kf kr
  have q := us.room; have q' := us.low
  refine ⟨c.accounts.pool, c.request, ?_⟩
  dsimp only at go
  split at go
  · rw [priced_split] at go
    obtain ⟨x, z, vl, g1⟩ := bind_ok.mp go
    obtain ⟨k0, fz, inside⟩ := valued_front a f (by omega) vl
    obtain ⟨_, z', rv, g2⟩ := bind_ok.mp g1
    have w0 := f.words.low; have w1 := party.high
    have s1 := fz.goes.ran.room
    have fv := fz.values a (by omega) (by omega) rv
    rw [k0, ite_eq_left (by decide)] at g2
    exact deposit_ends a fv (by have := fv.goes.ran.room; omega) g2
  · exact returned_ends a f.wide (by omega) go

end PerpUpG0004.LpDeposited
