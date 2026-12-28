/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Every accepted step of a pool's history calls only the programs that are `Named`. LpTargets.lean says at which positions the
  called programs stand; here the accounts there turn out to have one of the names, because the program compares their keys. So a
  step is accepted as well if every other call is refused, and then the premise about the called programs (`Fair`) is enough
  for what is proved with `Harmless`, which speaks of a call to any program.
-/
import PerpUpG0004.LpTargets
import PerpUpG0004.LpTaken

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.LpFair

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0003.Steps hiding Named
open PerpUpG0004.LpSteps (tokenProgram token_ok pool_ok key_ok signed_ok quote_ok)
open PerpUpG0004.LpFeeCalls hiding Named
open PerpUpG0004.LpCohortCalls hiding address_uses
open PerpUpG0004.EntryProofs
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Spaced Lengths Slots Plain Harmless stored64 call_checked)
open PerpUpG0004.LpBank (nameOf)
open PerpUpG0004.LpCollected (role)
open PerpUpG0004.LpPassing (past_acc past_key past_writable past_quote past_destination past_byte past_require)
open PerpUpG0004.LpTargets

theorem of_system {k : Pubkey} (h : k = ⟨0, 0, 0, 0⟩) : Named k := by rw [h]; unfold Named names; decide
theorem of_token {k : Pubkey} (h : k = tokenProgram) : Named k := by rw [h]; unfold Named names; decide
theorem of_core {k : Pubkey} (h : k = coreProgram) : Named k := by rw [h]; unfold Named names; decide

section
variable {room : UInt64 → Nat} {s t : SvmState} {arr data program count : UInt64} {n : Nat}

theorem checked_one {j : UInt64} (l : j.toNat < n) (h : Named (nameOf s arr j)) : Checked s arr n [j] := fun k m => by
  obtain rfl := List.mem_singleton.mp m; exact ⟨l, h⟩

theorem checked_two {i j : UInt64} (l : i.toNat < n ∧ j.toNat < n) (h : Named (nameOf s arr i)) (h' : Named (nameOf s arr j)) :
    Checked s arr n [i, j] := fun k m => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · exact ⟨l.1, h⟩
  · exact ⟨l.2, h'⟩

/-! ### The names, instruction by instruction -/

/-- The payment block names Core at its word 11. -/
theorem payment_core_at {block p x : UInt64} {u : Unit} (h : paymentBindings block p program s = .ok u t)
    (space : 184 ≤ s.stackSp.toNat) (at_ : s.readU64 (block + 88) = x) (low : s.stackSp.toNat ≤ block.toNat)
    (high : block.toNat + 104 ≤ ACC_MEM_LO.toNat) (nx : Near s x) : readPubkey s (x + 8) = coreProgram := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  steps [paymentBindings, LpSteps.acc_ok, keyAt, key_ok, requireQuoteMint, requireTokenProgram, requireCore, LpSteps.is_ok] at h
  obtain ⟨_, v, d, -, -, -, -, -, -, core, -⟩ := h
  have us := address_uses d space
  have e88 : (block + 88).toNat = block.toNat + 88 := plus (by simp; omega)
  have word : v.readU64 (block + 8 * Blk.core) = x := by
    rw [show block + 8 * Blk.core = block + 88 from rfl]; exact (us.r64 (by omega) (by omega)).trans at_
  rw [word] at core
  exact (us.name nx (by decide)).symm.trans (of_decide_eq_true core)

theorem claim_named (i : Input s arr 5) (stack : 4096 ≤ s.stackSp.toNat) (run : claimFees arr program s = .ok () t) :
    Checked s arr 5 [4] := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  unfold claimFees at run
  have a0 := past_acc run
  have a1 := past_acc a0
  have a2 := past_acc a1
  have a3 := past_acc a2
  have a4 := past_acc a3
  have go := past_writable <| past_writable <| past_writable a4
  obtain ⟨_, z1, pl, go1⟩ := bind_ok.mp go
  obtain ⟨rfl, u1, -⟩ := pool_ok pl (by omega)
  have go2 := past_key go1
  have go3 := past_quote go2
  obtain ⟨_, _, tk, -⟩ := bind_ok.mp go3
  have q := (token_ok.mp tk).1
  rw [u1.name (near (i.acc 4 (by decide)) (by omega)).1 (by decide)] at q
  exact checked_one (by decide) (of_token q)

theorem cancel_named (i : Input s arr 12) (stack : 4096 ≤ s.stackSp.toNat) (run : cancelLpRequest arr program count s = .ok () t) :
    Checked s arr 12 [10] := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  unfold cancelLpRequest at run
  obtain ⟨_, _, ac, -⟩ := bind_ok.mp run
  unfold checkCancelAccounts at ac
  obtain ⟨_, _, sg, a1⟩ := bind_ok.mp (past_acc ac)
  rw [(signed_ok.mp sg).2] at a1
  have a2 := past_writable <| past_acc <| past_writable <| past_acc <| past_writable <| past_acc <| past_writable <| past_acc <|
    past_writable <| past_acc a1
  have a3 : ∃ z, lpPool (role s arr 1) program s = .ok (role s arr 1 + 88) z ∧ Uses 184 s z ∧
      readPubkey z (role z arr 10 + 8) = tokenProgram := by
    split at a2
    all_goals
      first
      | have a2 := past_writable (past_acc a2)
      | skip
      obtain ⟨_, z1, pl, b1⟩ := bind_ok.mp (past_acc a2)
      obtain ⟨rfl, u1, -⟩ := pool_ok pl (by omega)
      obtain ⟨_, _, tk, -⟩ := bind_ok.mp (past_acc (past_key (past_acc (past_key (past_acc (past_key (past_acc b1)))))))
      exact ⟨_, pl, u1, (token_ok.mp tk).1⟩
  obtain ⟨z, -, u1, q⟩ := a3
  rw [show role z arr 10 = role s arr 10 from i.same u1.ran 10 (by decide),
    u1.name (near (i.acc 10 (by decide)) (by omega)).1 (by decide)] at q
  exact checked_one (by decide) (of_token q)

theorem orphan_named (i : Input s arr 13) (stack : 4096 ≤ s.stackSp.toNat) (run : recoverOrphan arr program s = .ok () t) :
    Checked s arr 13 [11] := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  unfold recoverOrphan at run
  obtain ⟨v, s0, al, a1⟩ := bind_ok.mp run
  obtain ⟨-, -, us⟩ := alloc_ok al (by decide) (by change 72 ≤ _; omega)
  have n72 : PoolVal.block.toNat = 72 := rfl
  have q0 := us.room
  obtain ⟨_, _, bw, a2⟩ := bind_ok.mp a1
  obtain rfl := (block_writable bw).symm
  have a3 := past_acc a2
  obtain ⟨_, z1, pl, a4⟩ := bind_ok.mp a3
  obtain ⟨rfl, u1, -⟩ := pool_ok pl (by omega)
  have u := us.trans u1
  have q1 := u.room
  obtain ⟨_, _, bb, -⟩ := bind_ok.mp a4
  have core := (bindings_ok bb (LpTerminal.block_of (i.keep u.ran)) (by omega)).2.2.2.2.2.2
  rw [show acct z1 arr Blk.core = role s arr 11 from i.same u.ran 11 (by decide),
    u.name (near (i.acc 11 (by decide)) (by omega)).1 (by decide)] at core
  exact checked_one (by decide) (of_core core)

theorem terminal_named (i : Input s arr 16) (stack : 4096 ≤ s.stackSp.toNat) (run : redeemResolved arr data program s = .ok () t) :
    Checked s arr 16 [11, 12] := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  unfold redeemResolved at run
  obtain ⟨_, _, ck, -⟩ := bind_ok.mp run
  have core := LpWithdrawals.redeemer_core i ck stack
  unfold checkRedeemer at ck
  obtain ⟨_, _, sg, a1⟩ := bind_ok.mp (past_acc ck)
  rw [(signed_ok.mp sg).2] at a1
  obtain ⟨_, _, bw, a4⟩ := bind_ok.mp (past_writable (past_acc a1))
  rw [block_writable bw] at a4
  have a8 := past_writable (past_acc (past_writable (past_acc a4)))
  obtain ⟨_, z1, pl, b1⟩ := bind_ok.mp (past_acc a8)
  obtain ⟨rfl, u1, -⟩ := pool_ok pl (by omega)
  have q1 := u1.room
  obtain ⟨_, _, bb, -⟩ := bind_ok.mp b1
  have token := (bindings_ok bb (LpTerminal.block_behind (i.keep u1.ran)) (by omega)).2.2.2.1
  rw [show acct z1 (arr + 8) Blk.token = role s arr 11 from
    ((LpTerminal.behind (i.keep u1.ran) (by decide)).2 Blk.token (by decide)).trans (i.same u1.ran 11 (by decide)),
    u1.name (near (i.acc 11 (by decide)) (by omega)).1 (by decide)] at token
  exact checked_two (by decide) (of_token token) (of_core core)

theorem execute_named (i : Input s arr 21) (stack : 4096 ≤ s.stackSp.toNat) (own : Near s program)
    (run : executeLpRequest arr program count s = .ok () t) : Checked s arr 21 [11, 12] := by
  rw [LpRequestSteps.request_split] at run
  obtain ⟨⟨_, _, _, _⟩, _, op, -⟩ := bind_ok.mp run
  have c := (LpRequestSteps.opened_ok op i stack own).2.2.1.accounts
  exact checked_two (by decide) (of_token c.token) (of_core c.core)

theorem collect_named (i : Input s arr 10) (stack : 4096 ≤ s.stackSp.toNat) (run : collectRequest arr program s = .ok () t) :
    Checked s arr 10 [9] := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  unfold collectRequest at run
  have a0 := past_acc run
  have a1 := past_acc a0
  have a2 := past_acc a1
  obtain ⟨_, _, sg, a3⟩ := bind_ok.mp a2
  rw [(signed_ok.mp sg).2] at a3
  have a4 := past_writable <| past_writable <| past_writable a3
  have a5 := past_writable (past_acc a4)
  have a6 := past_writable (past_acc a5)
  have a7 := past_acc a6
  have a8 := past_destination (past_acc a7)
  have a9 := past_acc a8
  have b0 := past_destination (past_acc a9)
  obtain ⟨_, z1, pl, b1⟩ := bind_ok.mp b0
  obtain ⟨rfl, u1, -⟩ := pool_ok pl (by omega)
  obtain ⟨_, _, ca, -⟩ := bind_ok.mp b1
  have q := (LpPayees.collecting_ok ca).2.2.2.2.2
  rw [show role z1 arr 9 = role s arr 9 from i.same u1.ran 9 (by decide),
    u1.name (near (i.acc 9 (by decide)) (by omega)).1 (by decide)] at q
  exact checked_one (by decide) (of_token q)

theorem fees_named (i : Input s arr 10) (stack : 4096 ≤ s.stackSp.toNat) (run : settleFeesAlone arr program s = .ok () t) :
    Checked s arr 10 [9] := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have size : Blk.size.toNat = 104 := rfl
  unfold settleFeesAlone at run
  obtain ⟨b, s0, al, run⟩ := bind_ok.mp run
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) (by omega)
  rw [size] at e us
  obtain ⟨z, ⟨u1, sz, -, words⟩, go1⟩ := LpPassing.filled i e sp us (setting_ok al) run
  obtain ⟨_, z1, pl, go2⟩ := bind_ok.mp go1
  have r1 := u1.room; have r1' := u1.low
  obtain ⟨rfl, u2, -⟩ := pool_ok pl (by omega)
  have u := u1.trans u2
  have r2 := u2.room; have r2' := u2.low
  have sz' := congrArg UInt64.toNat sz
  obtain ⟨_, z2, mb, go3⟩ := bind_ok.mp go2
  rw [LpPassing.market_same mb] at go3
  obtain ⟨_, _, pb, -⟩ := bind_ok.mp go3
  have slotOf (o j : UInt64) (m : (o, j) ∈ LpPassing.places) (l : o.toNat ≤ 96) : z1.readU64 (b + o) = role s arr j := by
    have : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
    exact (u2.r64 (by omega) (by omega)).trans (words (o, j) m)
  have core := payment_core_at pb (by omega) (x := role s arr 9) (slotOf 88 9 (by decide) (by decide)) (by omega) (by omega)
    ⟨Nat.le_trans u.low (near (s := s) (i.acc 9 (by decide)) (by omega)).1.1, (near (s := s) (i.acc 9 (by decide)) (by omega)).1.2⟩
  rw [u.name (near (i.acc 9 (by decide)) (by omega)).1 (by decide)] at core
  exact checked_one (by decide) (of_core core)

theorem deposit_named (i : Input s arr 11) (stack : 4096 ≤ s.stackSp.toNat) (run : requestDeposit arr data program s = .ok () t) :
    Checked s arr 11 [9, 10] :=
  checked_two (by decide) (of_token (LpTaken.deposit_token i stack run)) (of_system (LpTaken.deposit_system i stack run))

theorem redeem_named (i : Input s arr 11) (stack : 4096 ≤ s.stackSp.toNat) (run : requestRedeem arr data program s = .ok () t) :
    Checked s arr 11 [8, 9] :=
  checked_two (by decide) (of_token (LpTaken.redeem_token i stack run)) (of_system (LpAsked.redeem_prepared i stack run).2.1)

theorem settle_named (i : Input s arr 17) (stack : 8192 ≤ s.stackSp.toNat) (own : Near s program)
    (run : settleLocked arr data program s = .ok () t) : Checked s arr 17 [12, 16] := by
  obtain ⟨_, h⟩ := LpCohortSettled.settle_cohort_orders (fun _ => 0) i stack own
  have c := (h.2 () t run).1.settler
  exact checked_two (by decide) (of_core c.core) (of_system c.system)

theorem claimed_named (i : Input s arr 8) (own : Near s program) (stack : 2048 ≤ s.stackSp.toNat)
    (run : collectLocked arr program s = .ok () t) : Checked s arr 8 [7] :=
  checked_one (by decide) (of_token ((LpCollected.collect_orders i own stack).2 () t run).1.token)

theorem graduate_named (e : Laid s arr) (run : graduate arr data program s = .ok () t) : Checked s arr 30 six := by
  obtain ⟨ctx, values, clock, c, a, run⟩ := GraduationMoney.graduation_run run
  have h := run.before
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top := e.top; have room := e.room
  rw [handover_split] at h
  take_step r m first at h
  clear h
  unfold toChecked at first
  have n64 : Ctx.block.toNat = 64 := rfl
  have n56 : Val.block.toNat = 56 := rfl
  have n40 : (40 : UInt64).toNat = 40 := rfl
  take_step ctx' v1 al1 at first
  take_step values' v2 al2 at first
  take_step clock' v3 al3 at first
  obtain ⟨p1, sp1, u1⟩ := alloc_ok al1 (by decide) (by omega)
  have z1 : v1.stackSp.toNat = ctx'.toNat := by rw [sp1]
  obtain ⟨p2, sp2, u2⟩ := alloc_ok al2 (by decide) (by omega)
  have z2 : v2.stackSp.toNat = values'.toNat := by rw [sp2]
  obtain ⟨p3, sp3, u3⟩ := alloc_ok al3 (by decide) (by omega)
  rw [z1] at p2
  rw [z2] at p3
  rw [n64] at p1 u1; rw [n56] at p2 u2; rw [n40] at p3 u3
  take_step rc v4 ck at first
  have clocked := clock_wrote ck (by omega)
  past first
  take_step _x v5 d1 at first
  take_step _x v6 d2 at first
  take_step _x v7 d3 at first
  have o0 : (ctx' + Ctx.list).toNat = ctx'.toNat := by rw [show ctx' + Ctx.list = ctx' from UInt64.add_zero _]
  have o8 : (ctx' + Ctx.data).toNat = ctx'.toNat + 8 := plus (show ctx'.toNat + 8 < _ by omega)
  have o16 : (ctx' + Ctx.program).toNat = ctx'.toNat + 16 := plus (show ctx'.toNat + 16 < _ by omega)
  have us : Uses 160 s v7 := (((((u1.trans u2).trans u3).wrote clocked (by omega)).wrote (stored64 d1 (by omega))
    (by omega)).wrote (stored64 d2 (by omega)) (by omega)).wrote (stored64 d3 (by omega)) (by omega)
  take_step _x v8 fixed at first
  clear first
  have i := e.accounts.input
  steps [checkFixed, GraduationProofs.acc_ok, keyAt, systemKey, signer_ok, LpSteps.is_ok] at fixed
  obtain ⟨-, _, _, w, system, token, core, adapter, matcher, -, -, -, curve, -⟩ := fixed
  obtain rfl := (LpSteps.writes_ok w).symm
  intro j m
  simp only [six, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, of_system (LpFounded.key_back i us top (by decide) system)⟩
  · exact ⟨by decide, of_token (LpFounded.key_back i us top (by decide) token)⟩
  · exact ⟨by decide, of_core (LpFounded.key_back i us top (by decide) core)⟩
  · refine ⟨by decide, ?_⟩
    rw [show readPubkey s (role s arr 5 + 8) = _ from LpFounded.key_back i us top (by decide) adapter]
    unfold Named names; decide
  · refine ⟨by decide, ?_⟩
    rw [show readPubkey s (role s arr 6 + 8) = _ from LpFounded.key_back i us top (by decide) matcher]
    unfold Named names; decide
  · refine ⟨by decide, ?_⟩
    rw [show readPubkey s (role s arr 23 + 8) = _ from LpFounded.key_back i us top (by decide) curve]
    unfold Named names; decide

theorem reserve_named (a : ReservationProofs.Ten s arr) (run : reserveMarket arr data program s = .ok () t) :
    Checked s arr 10 [8, 9] := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top := a.top; have room := a.room
  obtain ⟨keys, c, ceiling, fee, buf, seeds, m, n, x, run⟩ := ReservationProofs.reservation_run run
  have h := run.prefix_
  unfold ReservationProofs.toCreate at h
  have n184 : Keys.block.toNat = 184 := rfl
  have n136 : Keys.number.toNat = 136 := rfl
  take_step k v0 al at h
  obtain ⟨e, sp0, u0⟩ := alloc_ok al (by decide) (by omega)
  rw [n184] at e u0
  past h
  take_step _x v1 d1 at h
  have o : (k + Keys.number).toNat = k.toNat + 136 := plus (show k.toNat + 136 < _ by omega)
  have us : Uses 184 s v1 := u0.wrote (stored64 d1 (by omega)) (by omega)
  take_step _x v2 fixed at h
  clear h
  steps [checkReserveFixed, GraduationProofs.acc_ok, keyAt, systemKey, signer_ok, LpSteps.is_ok] at fixed
  obtain ⟨-, _, _, w0, _, _, w1, _, _, w2, -, -, core, system, -⟩ := fixed
  obtain rfl := (LpSteps.writes_ok w0).symm
  obtain rfl := (LpSteps.writes_ok w1).symm
  obtain rfl := (LpSteps.writes_ok w2).symm
  exact checked_two (by decide) (of_core (LpFounded.key_back a.input us top (by decide) core))
    (of_system (LpFounded.key_back a.input us top (by decide) system))

/-! ### The run in which every other call is refused -/

variable {l : List UInt64}

/-- What a call of the System program for a new lot is assumed to do (`LpAsked.Zeroes`) holds with the refusals too. -/
theorem zeroes_guarded {sys lot : UInt64} (m : sys ∈ l) (z : LpAsked.Zeroes room s arr program n sys lot) :
    LpAsked.Zeroes room (guarded (To s arr l) s) arr program n sys lot := by
  intro key free fund seeds u v c run
  obtain ⟨u0, rfl, set⟩ : ∃ u0 : SvmState, u = guarded (To s arr l) u0 ∧ settingOf u0 = settingOf s :=
    ⟨{ u with cpiHandler := s.cpiHandler }, unguarded (congrArg Prod.fst c.setting), setting_mk rfl (congrArg Prod.snd c.setting :)⟩
  have only : Only (To s arr l) (createRecord (role s arr 0) (role s arr sys) (role s arr lot) program fund lotSize seeds) u0 :=
    create_targets fun _ _ q => ⟨sys, m, q⟩
  have run : createRecord (role s arr 0) (role s arr sys) (role s arr lot) program fund lotSize seeds (guarded (To s arr l) u0) =
    .ok () v := run
  unfold Only at only
  cases r : createRecord (role s arr 0) (role s arr sys) (role s arr lot) program fund lotSize seeds u0 with
  | ok a v0 =>
    rw [run, r] at only
    simp only [outcome, SvmStep.ok.injEq] at only
    obtain ⟨-, rfl⟩ := only
    exact z key free fund seeds u0 v0 ⟨c.stack, c.top, c.own, set, ⟨c.housed.accounts, c.housed.beside, c.housed.sized⟩, c.names,
      c.still⟩ r
  | _ => rw [run, r] at only; simp [outcome] at only

theorem leaving_guarded {p : UInt64} {own bound js : List UInt64} (h : LpLeaving.Accepted room s t arr program n p own bound js)
    (i : Input s arr n) (mine : Near s program) (stack : 8192 ≤ s.stackSp.toNat) (spaced : Spaced room s arr n)
    (lens : Lengths room s arr n) (kp : KeyApart s arr p js) : ∃ l, Checked s arr n l ∧
      LpLeaving.Accepted room (guarded (To s arr l) s) (guarded (To s arr l) t) arr program n p own bound js := by
  have less : 4096 ≤ s.stackSp.toNat := by omega
  cases h with
  | fees run km kf =>
    exact ⟨_, fees_named i less run, .fees (through (fees_targets i mine less spaced lens kp km kf) run) km kf⟩
  | claim run => exact ⟨_, claim_named i less run, .claim (through claim_targets run)⟩
  | collect run => exact ⟨_, collect_named i less run, .collect (through (receipt_targets i mine less) run)⟩
  | cancel run alone kr => exact ⟨_, cancel_named i less run, .cancel (through (cancel_targets i mine less) run) alone kr⟩
  | terminal run km kf =>
    exact ⟨_, terminal_named i less run, .terminal (through (resolved_targets i stack spaced lens) run) km kf⟩
  | orphan run km kf => exact ⟨_, orphan_named i less run, .orphan (through (recovery_targets i stack spaced lens) run) km kf⟩
  | deposit run kq =>
    exact ⟨_, deposit_named i less run, .deposit (through (ask_deposit_targets i mine less run spaced lens kp kq) run) kq⟩
  | redeem run kq alone lot =>
    exact ⟨_, redeem_named i less run, .redeem (through (ask_redeem_targets i mine less run spaced lens kp kq lot) run) kq alone
      fun no => ⟨(lot no).1, zeroes_guarded (by simp) (lot no).2⟩⟩
  | execute run kind alone km kf kr =>
    exact ⟨_, execute_named i less mine run,
      .execute (through (deposit_targets i mine stack kind spaced lens alone kp km kf kr) run) kind alone km kf kr⟩

theorem founding_guarded {own bound js : List UInt64} (h : LpFounded.Accepted s t arr program n own bound js) :
    ∃ l, Checked s arr n l ∧ LpFounded.Accepted (guarded (To s arr l) s) (guarded (To s arr l) t) arr program n own bound js := by
  cases h with
  | graduate run e =>
    exact ⟨_, graduate_named e run, .graduate (through (graduate_targets e) run)
      ⟨⟨guarded_input e.accounts.input, e.accounts.distinct⟩, e.top, e.room⟩⟩
  | reserve run a deep =>
    exact ⟨_, reserve_named a run, .reserve (through (reserve_targets a deep) run)
      ⟨guarded_input a.input, a.distinct, a.room, a.top⟩ deep⟩

theorem request_guarded (h : LpRequested.Accepted room s t arr program count) : ∃ l, Checked s arr 21 l ∧
    LpRequested.Accepted room (guarded (To s arr l) s) (guarded (To s arr l) t) arr program count := by
  obtain ⟨e, payees, run⟩ := h
  have less := e.stack
  have run' := through (redemption_targets e) run
  have named := execute_named e.input (by omega) e.own run
  obtain ⟨i, lens, spaced, stack, own, redeems, alone, ⟨k1, k2, k3, k4, k5, k6, k7⟩⟩ := e
  obtain ⟨p1, p2, p3⟩ := payees
  exact ⟨_, named, ⟨guarded_input i, lens, spaced, stack, own, redeems, alone, ⟨k1, k2, k3, k4, k5, k6, k7⟩⟩,
    ⟨p1, p2, p3⟩, run'⟩

theorem settling_guarded (h : LpCohortSettled.Accepted room s t arr data program) : ∃ l, Checked s arr 17 l ∧
    LpCohortSettled.Accepted room (guarded (To s arr l) s) (guarded (To s arr l) t) arr data program := by
  obtain ⟨i, stack, own, run, lens, layout⟩ := h
  refine ⟨_, settle_named i stack own run, guarded_input i, stack, own, through (settle_targets i stack own) run, lens, ?_⟩
  cases layout; constructor <;> assumption

end

/-! ### The premise can be met -/

/-- The place of the balance of a token account, from the account info that a call lists for it. -/
def balanceAt (info : CpiAccountInfo) : UInt64 := info.lamportsPtr + 80

/-- What a transfer of `n` from `a` to `b` leaves of the memory `m`. -/
def moved (m : UInt64 → UInt8) (a b n : UInt64) : UInt64 → UInt8 :=
  let u := ({ mem := m } : SvmState).writeU64 a (memReadU64 m a - n)
  (u.writeU64 b (u.readU64 b + n)).mem

/-- Called programs that do something: a call to the Token program with the tag of `TransferChecked` takes the amount from the balance
    of the first account and adds it to that of the third, and a call to `W` makes its first account a lot. Every other call is
    accepted and changes nothing. -/
def moving (W : Pubkey) (m : UInt64 → UInt8) (inv : CpiInvocation) : UInt64 × (UInt64 → UInt8) :=
  if memReadPubkey m inv.progKeyPtr = W then
    match inv.infos with
    | a :: _ => (0, (({ mem := m } : SvmState).writeU64 (a.lamportsPtr + 16) lotMagic).mem)
    | _ => (0, m)
  else if memReadPubkey m inv.progKeyPtr = tokenProgram ∧ m inv.dataPtr = 12 then
    match inv.infos with
    | a :: _ :: b :: _ => (0, moved m (balanceAt a) (balanceAt b) (memReadU64 m (inv.dataPtr + 1)))
    | _ => (0, m)
  else (0, m)

/-- They do move the balances. -/
theorem moving_moves {W : Pubkey} {m : UInt64 → UInt8} {inv : CpiInvocation} {a c b : CpiAccountInfo} {l : List CpiAccountInfo}
    (infos : inv.infos = a :: c :: b :: l) (ne : W ≠ tokenProgram) (key : memReadPubkey m inv.progKeyPtr = tokenProgram)
    (tag : m inv.dataPtr = 12) (apart : (balanceAt a).toNat + 8 ≤ (balanceAt b).toNat ∨ (balanceAt b).toNat + 8 ≤ (balanceAt a).toNat)
    (low : (balanceAt a).toNat + 8 < 2 ^ 64 ∧ (balanceAt b).toNat + 8 < 2 ^ 64) :
    let n := memReadU64 m (inv.dataPtr + 1)
    memReadU64 (moving W m inv).2 (balanceAt a) = memReadU64 m (balanceAt a) - n ∧
      memReadU64 (moving W m inv).2 (balanceAt b) = memReadU64 m (balanceAt b) + n := by
  intro n
  have e : moving W m inv = (0, moved m (balanceAt a) (balanceAt b) n) := by
    unfold moving
    rw [ite_eq_right fun z => ne (z.symm.trans key), ite_eq_left ⟨key, tag⟩, infos]
  rw [e]
  let s : SvmState := { mem := m }
  let u := s.writeU64 (balanceAt a) (memReadU64 m (balanceAt a) - n)
  constructor
  · refine Eq.trans (b := u.readU64 (balanceAt a)) ?_ (SvmState.readU64_writeU64_same ..)
    exact (wrote64 u (p := balanceAt b) (v := u.readU64 (balanceAt b) + n) low.2).r64 (by omega) (by omega)
  · refine Eq.trans (b := u.readU64 (balanceAt b) + n) (SvmState.readU64_writeU64_same ..) ?_
    exact congrArg (· + n) ((wrote64 s (p := balanceAt a) (v := memReadU64 m (balanceAt a) - n) low.1).r64 (by omega) (by omega))

/-- **The premise `Fair` can be met by called programs that move tokens**, and it asks nothing of a call to `W` itself: `moving` meets
    it, for every `W` that is none of the called programs. -/
theorem moving_fair {W : Pubkey} {K : UInt64 → Prop} {s : SvmState} {x : UInt64} (h : s.cpiHandler = moving W) (other : ¬ Named W) (mine : K x) :
    Fair W K s x := fun u t ix infos n seeds q rc e _ housed listing target run plain => by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have g : u.cpiHandler = moving W := (congrArg Prod.fst e).trans h
  obtain ⟨room, housed⟩ := housed
  have ax := housed.accounts x mine
  have big := ax.2
  -- A balance of a listed account is none of the bytes that count.
  have far (y : UInt64) (k : K y) (r : SvmState) (v : UInt64) (a : UInt64) (l : x.toNat + 40 ≤ a.toNat) (l' : a.toNat < x.toNat + 96) :
      (r.writeU64 (y + 72 + 80) v).mem a = r.mem a := by
    have ay := (housed.accounts y k).2
    have z : (y + 72 + 80).toNat = y.toNat + 152 := by
      rw [UInt64.add_assoc]; exact plus (by simp; omega)
    refine (wrote64 r (by omega)).mem a ?_
    rcases (housed.beside y x k mine).1 with rfl | b | b <;> omega
  have after (a : UInt64) (l : x.toNat + 40 ≤ a.toNat) (l' : a.toNat < x.toNat + 96) :
      (moving W u.mem (callOf u ix infos n seeds q)).2 a = u.mem a := by
    have no : memReadPubkey u.mem (callOf u ix infos n seeds q).progKeyPtr ≠ W := fun z => other (z ▸ target)
    unfold moving
    rw [ite_eq_right no]
    split
    · split
      · rename_i i _ j _ eq
        obtain ⟨-, y, -, -, ey, ky⟩ := listing i (by rw [eq]; simp)
        obtain ⟨-, z, -, -, ez, kz⟩ := listing j (by rw [eq]; simp)
        unfold moved balanceAt
        rw [ey, ez]
        exact (far z kz _ _ a l l').trans (far y ky _ _ a l l')
      · rfl
    · rfl
  have same (a : UInt64) (l : x.toNat + 40 ≤ a.toNat) (l' : a.toNat < x.toNat + 96) : t.mem a = u.mem a := by
    have z := (call_checked run).2
    rw [g] at z
    rw [z]
    dsimp only
    split
    · exact after a l l'
    · rfl
  have at_ (k : UInt64) (l : k.toNat ≤ 96) : (x + k).toNat = x.toNat + k.toNat := plus (by omega)
  have e40 := at_ 40 (by decide); have e80 := at_ 80 (by decide); have e88 := at_ 88 (by decide)
  have n40 : (40 : UInt64).toNat = 40 := rfl
  have n80 : (80 : UInt64).toNat = 80 := rfl
  have n88 : (88 : UInt64).toNat = 88 := rfl
  exact plain.words (key_same (by omega) fun a l r => same a (by omega) (by omega))
    (read64_same (by omega) fun a l r => same a (by omega) (by omega)) (read64_same (by omega) fun a l r => same a (by omega) (by omega))

end PerpUpG0004.LpFair
