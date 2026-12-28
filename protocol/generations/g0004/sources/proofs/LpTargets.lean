/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Which programs the Wrapper calls. The history of a pool assumes of the called programs that they make no account a lot or an epoch
  record of the Wrapper (`Fair`). That cannot be assumed of the Wrapper itself, which writes both marks, and a program may call
  itself. So the premise speaks only of calls to the programs that are `Named` here, and it is proved from the program that every
  call of an accepted step goes to an account whose key the program has compared with one of these names.
-/
import PerpUpG0004.CallSends
import PerpUpG0004.LpLeaving
import PerpUpG0004.LpFounded
import PerpUpG0004.LpRequested
import PerpUpG0004.LpWithdrawals
import PerpUpG0004.LpPayees
import PerpUpG0004.LpDepositValue

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.LpTargets

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls PerpUpG0004.LpFeesSettled PerpUpG0004.LpCohortCalls PerpUpG0004.LpCohortStages
open PerpUpG0004.CallSends
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.LpCollected (role)
open PerpUpG0004.LpWithdrawals (Stays claimed)
open PerpUpG0004.LpAsked (Note Stage noted asks depositHead depositEnd depositNotes redeemHead redeemNotes redeemOpen redeemEnd lotWritable)
open PerpUpG0004.CallFrame (Housed Spaced Lengths Slots Names Plain Harmless housed_slots)

instance (b p : UInt64) : Silent (requireOwnerless b p) := by silent [requireOwnerless]

/-- The programs that the Wrapper calls: the System program, the Token program, Core, the price adapter, the matcher and the Curve.
    All six are constants of the program. -/
def names : List Pubkey := [⟨0, 0, 0, 0⟩, tokenProgram, coreProgram,
  ⟨ADAPTER_PROGRAM_0, ADAPTER_PROGRAM_1, ADAPTER_PROGRAM_2, ADAPTER_PROGRAM_3⟩,
  ⟨MATCHER_PROGRAM_0, MATCHER_PROGRAM_1, MATCHER_PROGRAM_2, MATCHER_PROGRAM_3⟩,
  ⟨CURVE_PROGRAM_0, CURVE_PROGRAM_1, CURVE_PROGRAM_2, CURVE_PROGRAM_3⟩]

def Named (k : Pubkey) : Prop := k ∈ names

/-- **What is assumed of the called programs**: no accepted call to one of the programs that are `Named` makes the account at `x` a
    lot or an epoch record of `W`. It speaks only of calls by the called programs of `s` that are given accounts of `K`, while these
    are `Housed` and have the keys that they have in `s`. The source is the runtime: only the owner of an account writes its data, so
    of these programs only one that owns the account could write a mark, and an account goes to another owner only with its data
    zeroed. It says nothing about a call to the Wrapper itself, and the steps make none (`harmless_of_fair`). -/
def Fair (W : Pubkey) (K : UInt64 → Prop) (s : SvmState) (x : UInt64) : Prop :=
  ∀ (u t : SvmState) (ix infos n seeds q rc : UInt64), settingOf u = settingOf s → Names K s u → (∃ room, Housed room K u) →
    Listing K (callOf u ix infos n seeds q) → Named (readPubkey u (callOf u ix infos n seeds q).progKeyPtr) →
    sysInvokeSignedC ix infos n seeds q u = .ok rc t → Plain W u x → Plain W t x

/-- The calls that go to one of the accounts at the positions `l`. -/
def To (s : SvmState) (arr : UInt64) (l : List UInt64) : Calls := fun _ i => ∃ j ∈ l, i.progKeyPtr = role s arr j + 8

/-- The accounts at the positions `l` have the key of a program that is `Named`. -/
def Checked (s : SvmState) (arr : UInt64) (n : Nat) (l : List UInt64) : Prop := ∀ j ∈ l, j.toNat < n ∧ Named (readPubkey s (role s arr j + 8))

section
variable {W : Pubkey} {K : UInt64 → Prop} {Q : Calls} {s t : SvmState} {x arr : UInt64} {n : Nat} {l : List UInt64}

/-- A state with the refusals of `s` is one with the called programs of `s`, and these refusals put before them. -/
theorem unguarded {u : SvmState} (h : u.cpiHandler = (guarded Q s).cpiHandler) : u = guarded Q { u with cpiHandler := s.cpiHandler } := by
  cases u
  dsimp only at h
  subst h
  rfl

/-- A refused call is not accepted. -/
theorem refused {ix infos k seeds q rc : UInt64} (no : ¬ Q s.mem (callOf s ix infos k seeds q)) :
    sysInvokeSignedC ix infos k seeds q (guarded Q s) ≠ .ok rc t := by
  intro h
  change ¬ Q s.mem (decodeCpiInvocation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) at no
  unfold sysInvokeSignedC guarded at h
  simp only [no, ite_false] at h
  repeat' split at h
  all_goals simp_all

theorem harmless_of_fair (h : Fair W (Slots s arr n) s x) (c : Checked s arr n l) :
    Harmless W (Slots s arr n) (guarded (To s arr l) s) x := by
  intro u t ix infos k seeds q rc same named housed listing run plain
  have e : u = guarded (To s arr l) { u with cpiHandler := s.cpiHandler } := unguarded (congrArg Prod.fst same)
  by_cases yes : To s arr l u.mem (callOf u ix infos k seeds q)
  · obtain ⟨j, m, goes⟩ := yes
    have o : Only (To s arr l) (sysInvokeSignedC ix infos k seeds q) { u with cpiHandler := s.cpiHandler } := only_call ⟨j, m, goes⟩
    unfold Only at o
    rw [← e, run] at o
    cases r : sysInvokeSignedC ix infos k seeds q { u with cpiHandler := s.cpiHandler } with
    | err a b => rw [r] at o; exact absurd o (by simp [outcome])
    | ok a b =>
      rw [r] at o
      simp only [outcome, SvmStep.ok.injEq] at o
      obtain ⟨rfl, rfl⟩ := o
      obtain ⟨lj, key⟩ := c j m
      refine h { u with cpiHandler := s.cpiHandler } b ix infos k seeds q rc (setting_mk rfl (congrArg Prod.snd same :)) named (housed.imp fun _ h => ⟨h.accounts, h.beside, h.sized⟩) listing ?_ r plain
      change Named (readPubkey u (callOf u ix infos k seeds q).progKeyPtr)
      rw [goes, named _ ⟨j, lj, rfl⟩]
      exact key
  · rw [e] at run
    exact absurd run (refused yes)

/-- An accepted run that makes only calls of `Q` is accepted as well if every other call is refused. -/
theorem through {α : Type} {f : SolanaM α} {a : α} (o : Only Q f s) (run : f s = .ok a t) : f (guarded Q s) = .ok a (guarded Q t) := by
  unfold Only at o; rw [run] at o; exact o

/-- Of an accepted run, only what it goes through counts. -/
theorem only_run {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {c : β} (run : (m >>= f) s = .ok c t) (a : Only Q m s)
    (b : ∀ x u, m s = .ok x u → f x u = .ok c t → Only Q (f x) u) : Only Q (m >>= f) s :=
  only_bind a fun x u e => b x u e <| by
    obtain ⟨y, v, e1, e2⟩ := bind_ok.mp run
    rw [e] at e1; cases e1; exact e2

theorem guarded_input (i : Input s arr n) : Input (guarded Q s) arr n := ⟨i.low, i.high, i.acc, i.apart⟩
end

/-! ### The orders and where they go -/

/-- Every one of these orders goes to the program at one of the places `ps`. -/
def Goes (ps : List UInt64) (l : List Calls) : Prop := ∀ c ∈ l, ∀ m i, c m i → ∃ p ∈ ps, i.progKeyPtr = p + 8

section
variable {ps : List UInt64} {l k : List Calls} {p : UInt64}

theorem Goes.nil : Goes ps [] := fun _ m => absurd m List.not_mem_nil
theorem Goes.one {c : Calls} (h : ∀ m i, c m i → i.progKeyPtr = p + 8) (q : p ∈ ps) : Goes ps [c] := fun d m a b e => by
  obtain rfl := List.mem_singleton.mp m; exact ⟨p, q, h a b e⟩
theorem Goes.cons {c : Calls} (h : ∀ m i, c m i → i.progKeyPtr = p + 8) (q : p ∈ ps) (x : Goes ps l) : Goes ps (c :: l) := fun d m => by
  rcases List.mem_cons.mp m with rfl | m
  · exact fun a b e => ⟨p, q, h a b e⟩
  · exact x d m
theorem Goes.append (x : Goes ps l) (y : Goes ps k) : Goes ps (l ++ k) := fun c m => (List.mem_append.mp m).elim (x c) (y c)
theorem Goes.cut {c : Prop} [Decidable c] (x : Goes ps l) (y : Goes ps k) : Goes ps (if c then l else k) := by
  split <;> assumption

variable {P a : UInt64 → UInt64}

theorem opening_goes {status place : UInt64} (q : P Blk.core ∈ ps) : Goes ps (opening P status place) :=
  .cut .nil <| .cut (.one (fun _ _ h => h.1) q) <| .cut (.one (fun _ _ h => h.1) q) .nil

theorem fees_goes {status reward lp buffer : UInt64} (q : P Blk.core ∈ ps) : Goes ps (fees P status reward lp buffer) :=
  .cut .nil <| .append (.cut .nil <| .one (fun _ _ h => h.1) q) <| .append (.cut .nil <| .one (fun _ _ h => h.1.1) q) <|
    .cut .nil <| .cons (fun _ _ h => h.1.1) q <| .one (fun _ _ h => h.1) q

theorem creation_goes {system payer target held fund size : UInt64} {owner : Pubkey} (q : system ∈ ps) :
    Goes ps (LpCreated.creation system payer target held fund size owner) :=
  .append (.cut (.one (fun _ _ h => h.1) q) .nil) <| .cons (fun _ _ h => h.1) q <| .one (fun _ _ h => h.1) q

theorem giving_goes {amount : UInt64} (q : a 11 ∈ ps) : Goes ps (LpExecuteSteps.giving a amount) := .cut .nil <| .one (fun _ _ h => h.1) q

theorem paying_goes {s : SvmState} {person : Pubkey} {c : Transfer} (q : c.token ∈ ps) : Goes ps (LpPayees.paying s person c) :=
  .cut .nil <| .one (fun _ _ h => h.1.1) q
end

/-- Orders that go to accounts of the list are calls `To` them. -/
theorem goes_only {α : Type} {f : SolanaM α} {s : SvmState} {arr : UInt64} {js : List UInt64} {l : List Calls} (h : Makes l f s)
    (g : Goes (js.map (role s arr)) l) : Only (To s arr js) f s :=
  h.only _ fun c m mem i e => by
    obtain ⟨p, q, z⟩ := g c m mem i e
    obtain ⟨j, mj, rfl⟩ := List.mem_map.mp q
    exact ⟨j, mj, z⟩

/-! ### Settlements, collections and redemptions of the locked shares -/

section
variable {room : UInt64 → Nat} {s t : SvmState} {arr data program count : UInt64}

/-- **`SettleLocked` calls only Core and the System program**, whether it is accepted or not. -/
theorem settle_targets (i : Input s arr 17) (stack : 8192 ≤ s.stackSp.toNat) (own : Near s program) :
    Only (To s arr [12, 16]) (settleLocked arr data program) s := by
  obtain ⟨g, h, -⟩ := LpCohortSettled.settle_cohort_orders (data := data) (fun _ => 0) i stack own
  have core : acct s (arr + 8) Blk.core ∈ [(12 : UInt64), 16].map (role s arr) := by
    rw [show acct s (arr + 8) Blk.core = role s arr 12 from (LpTerminal.behind i (by decide)).2 _ (by decide)]; simp
  exact goes_only h <| .append (.append (opening_goes core) (fees_goes core)) <| .append (creation_goes (by simp)) <|
    .cut .nil <| .one (fun _ _ h => h.1) core

/-- **`CollectLocked` calls only the Token program.** -/
theorem collect_targets (i : Input s arr 8) (own : Near s program) (stack : 2048 ≤ s.stackSp.toNat) :
    Only (To s arr [7]) (collectLocked arr program) s :=
  goes_only (LpCollected.collect_orders i own stack).1 <| .cut .nil <| .one (p := role s arr 7) (fun _ _ h => h.1.1) (by simp)

/-- **`ExecuteLpRequest` for a request to redeem calls only Core and the Token program.** -/
theorem redemption_targets (h : LpRequested.Entry room s arr program count) :
    Only (To s arr [11, 12]) (executeLpRequest arr program count) s := by
  obtain ⟨w, k, -⟩ := LpRequested.request_orders h
  have eb := (LpTerminal.behind h.input (by decide)).2
  have core : acct s (arr + 8) Blk.core ∈ [(11 : UInt64), 12].map (role s arr) := by
    rw [show acct s (arr + 8) Blk.core = role s arr 12 from eb _ (by decide)]; simp
  have token : acct s (arr + 8) Blk.token ∈ [(11 : UInt64), 12].map (role s arr) := by
    rw [show acct s (arr + 8) Blk.token = role s arr 11 from eb _ (by decide)]; simp
  refine goes_only k ?_
  cases w with
  | priced g =>
    exact .append (.append (opening_goes core) (fees_goes core)) <| .cut (giving_goes (by simp)) <|
      .cons (fun _ _ h => h.1) token <| .cut .nil <| .one (fun _ _ h => h.1) core
  | unpriced owed => exact giving_goes (by simp)

/-! ### Collected and cancelled requests -/

theorem receipt_targets (i : Input s arr 10) (own : Near s program) (stack : 4096 ≤ s.stackSp.toNat) :
    Only (To s arr [9]) (collectRequest arr program) s :=
  goes_only (LpPayees.receipt_orders i own stack).1 <| .append (paying_goes (by simp)) (paying_goes (by simp))

theorem cancel_targets (i : Input s arr 12) (own : Near s program) (stack : 4096 ≤ s.stackSp.toNat) :
    Only (To s arr [10]) (cancelLpRequest arr program count) s := by
  obtain ⟨_, -, h, -⟩ := LpPayees.cancel_orders (count := count) i own stack
  exact goes_only h (paying_goes (by simp))

/-! ### Fees -/

/-- A step that calls nobody makes no other call. -/
theorem still {α : Type} {Q : Calls} {f : SolanaM α} {s : SvmState} [Silent f] : Only Q f s := (quiet f s).only Q

theorem claim_targets : Only (To s arr [4]) (claimFees arr program) s := by
  unfold claimFees
  refine only_bind still fun _ _ l1 => only_bind still fun _ _ l2 => only_bind still fun _ _ l3 => only_bind still fun _ _ l4 =>
    only_bind still fun token _ l5 => ?_
  obtain rfl := (reads l1).symm
  obtain rfl := (reads l2).symm
  obtain rfl := (reads l3).symm
  obtain rfl := (reads l4).symm
  obtain ⟨rfl, e⟩ := acc_ok.mp l5
  obtain rfl := e.symm
  iterate 17 refine only_bind still fun _ _ _ => ?_
  exact only_bind (transfer_signed_sends fun _ _ _ key _ => ⟨4, by simp, key⟩) fun _ _ _ => still

/-- `settleFeesAlone` up to the end of its checks: the block and the pool's data. -/
def feesHead (arr program : UInt64) : SolanaM (UInt64 × UInt64) := do
  let block ← stackAlloc Blk.size
  storeU64 block 0 (← acc arr 0)
  storeU64 block 16 (← acc arr 1)
  storeU64 block 24 (← acc arr 2)
  storeU64 block 40 (← acc arr 3)
  storeU64 block 48 (← acc arr 4)
  storeU64 block 56 (← acc arr 5)
  storeU64 block 64 (← acc arr 6)
  storeU64 block 72 (← acc arr 7)
  storeU64 block 80 (← acc arr 8)
  storeU64 block 88 (← acc arr 9)
  Wrapper.requireWritable (← acc arr 0)
  Wrapper.requireWritable (← acc arr 1)
  Wrapper.requireWritable (← acc arr 2)
  Wrapper.requireWritable (← acc arr 4)
  Wrapper.requireWritable (← acc arr 6)
  let p ← lpPool (← acc arr 0) program
  marketBindings block p
  paymentBindings block p program
  pure (block, p)

instance (arr program : UInt64) : Silent (feesHead arr program) := by silent [feesHead]

theorem fees_split (arr program : UInt64) : settleFeesAlone arr program = feesHead arr program >>= fun x => settleFees x.1 x.2 := by
  unfold settleFeesAlone feesHead
  simp only [bind_assoc, pure_bind]

/-- The fee settlement of a block calls the program that the block names as Core. -/
theorem settled_targets {Q : Calls} {block p : UInt64} (b : Block s block) (room : 3104 ≤ s.stackSp.toNat)
    (hp : p = acct s block Blk.pool + 88) (to : ∀ m i, i.progKeyPtr = acct s block Blk.core + 8 → Q m i) :
    Only Q (settleFees block p) s := by
  subst hp
  obtain ⟨_, _, _, _, r⟩ := fees_runs b room
  refine r.1.only Q fun c m mem i e => ?_
  obtain ⟨q, mq, z⟩ := fees_goes (ps := [acct s block Blk.core]) (by simp) c m mem i e
  exact to mem i (List.mem_singleton.mp mq ▸ z)

theorem fees_targets (i : Input s arr 10) (own : Near s program) (stack : 4096 ≤ s.stackSp.toNat)
    (spaced : Spaced room s arr 10) (lens : Lengths room s arr 10) (kp : KeyApart s arr 0 [1, 2, 4, 6])
    (km : KeyApart s arr 1 [2, 4, 6]) (kf : KeyApart s arr 2 [1, 4, 6]) : Only (To s arr [9]) (settleFeesAlone arr program) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  rw [fees_split]
  refine only_bind still fun x u e => ?_
  have r1 : (feesHead arr program >>= fun y => if y = x then pure () else SolanaM.require false 0) s = .ok () u :=
    bind_ok.mpr ⟨x, u, e, by rw [ite_eq_left rfl]; rfl⟩
  unfold feesHead at r1
  simp only [bind_assoc, pure_bind] at r1
  obtain ⟨b, s0, al, r1⟩ := bind_ok.mp r1
  obtain ⟨ea, sp, us⟩ := alloc_ok al (by decide) (by have : Blk.size.toNat = 104 := rfl; omega)
  rw [show Blk.size.toNat = 104 from rfl] at ea us
  obtain ⟨z, f, go1⟩ := LpPassing.filled i ea sp us (setting_ok al) r1
  obtain ⟨_, z1, pl, go2⟩ := bind_ok.mp go1
  obtain ⟨_, z2, mb, go3⟩ := bind_ok.mp go2
  rw [LpPassing.market_same mb] at go3
  obtain ⟨_, z3, pb, go4⟩ := bind_ok.mp go3
  obtain ⟨rfl, r⟩ := LpPassing.fees_ready i own stack spaced lens kp km kf ea f pl pb
  split at go4
  rotate_left
  · exact absurd (require_ok.mp go4).1 (by decide)
  rename_i q
  obtain rfl := (pure_ok.mp go4).2
  obtain rfl := q.symm
  have q := r.goes.ran.room
  have r0 := f.1.room; have r0' := f.1.low
  obtain ⟨-, u2, -⟩ := pool_ok pl (by omega)
  have r2 := u2.room; have r2' := u2.low
  have u3 := LpPassing.payment_uses pb (by omega)
  have sz := congrArg UInt64.toNat f.2.1
  have core : acct u b Blk.core = role s arr 9 := by
    have : (b + 8 * Blk.core).toNat = b.toNat + 88 := plus (n := 88) (by simp; omega)
    exact ((u2.trans u3).r64 (by omega) (by omega)).trans (f.2.2.2 (88, 9) (by decide))
  exact settled_targets r.block (by omega) (by rw [r.at0]) fun _ _ key => ⟨9, by simp, by rw [key, core]⟩

/-! ### Creations and payments -/

theorem create_targets {Q : Calls} {payer system target owner fund size seeds : UInt64} (to : ∀ m i, i.progKeyPtr = system + 8 → Q m i) :
    Only Q (createRecord payer system target owner fund size seeds) s := by
  unfold createRecord fundAddress
  refine only_bind (only_bind still fun held _ _ => ?_) fun _ _ _ => only_bind (allocate_sends fun m i _ key _ => to m i key) fun _ _ _ =>
    assign_sends fun m i _ key _ => to m i key
  split
  · exact system_transfer_sends fun m i _ key _ => to m i key
  · exact still

theorem pay_targets {Q : Calls} {way token escrow dest mint amount : UInt64} (tk : s.readU64 way = token) (stack : 16 ≤ s.stackSp.toNat)
    (low : s.stackSp.toNat ≤ way.toNat) (high : way.toNat + 40 ≤ ACC_MEM_LO.toNat) (to : ∀ m i, i.progKeyPtr = token + 8 → Q m i) :
    Only Q (payAsset way escrow dest mint amount) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold payAsset payFromEscrow
  refine only_bind still fun args z0 al => only_bind still fun _ z1 s1 => only_bind still fun _ z2 s2 => only_bind still fun _ _ l1 =>
    only_bind still fun _ _ l2 => only_bind still fun _ _ l3 => ?_
  obtain ⟨us, -, -, -, -⟩ := LpSteps.prepared (mint := mint) (amount := amount) al stack
  rw [← store64_ok.mp s1, ← store64_ok.mp s2] at us
  obtain ⟨rfl, e⟩ := load64_ok.mp l1
  obtain rfl := e.symm
  obtain rfl := (reads l2).symm
  obtain rfl := (reads l3).symm
  rw [show way + Way.token = way from UInt64.add_zero _, us.r64 (by omega) (by omega), tk]
  split
  · exact transfer_signed_sends fun m i _ key _ => to m i key
  · exact still

/-- The asset goes back with a call of the program whose account stands at `way`. -/
theorem back_targets {Q : Calls} {way token escrow dest mint pool owner request lot : UInt64} (w : LpCancelled.Words s way pool owner request lot)
    (tk : s.readU64 way = token) (stack : 16 ≤ s.stackSp.toNat) (ap : Account pool) (ar : Account request)
    (to : ∀ m i, i.progKeyPtr = token + 8 → Q m i) : Only Q (giveAssetBack way escrow dest mint) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := w.low; have h2 := w.high
  unfold giveAssetBack
  refine only_bind still fun _ _ l1 => only_bind still fun _ _ l2 => only_bind still fun owed _ ow => only_bind still fun _ _ l3 => ?_
  obtain rfl := (reads l1).symm
  obtain rfl := (reads l2).symm
  obtain ⟨e, -⟩ := LpRedeemSteps.owed_ok ow
  obtain rfl := e.symm
  obtain rfl := (reads l3).symm
  have rest {q m a : UInt64} : Only Q (recordEnd way q m >>= fun _ => payAsset way escrow dest mint a >>= fun _ => closeEnded way) _ :=
    only_bind still fun _ z rec' => by
      have rz := LpExecuteSteps.record_ran rec' w.pool_ w.request_ ap ar
      have q1 := rz.room; have q2 := rz.low
      exact only_bind (pay_targets ((rz.r64 (by omega) (by omega)).trans tk) (by omega) (by omega) h2 to) fun _ _ _ => still
  split
  · exact rest
  · exact rest

/-- The claim of a market that is resolved or gone calls the program that the block names as Core. -/
theorem claimed_targets {Q : Calls} {block status : UInt64} (b : Block s block) (stack : 272 ≤ s.stackSp.toNat)
    (known : knownMarket (acct s block Blk.market) (acct s block Blk.pool + 88) s = .ok status s) (late : status ≥ 2)
    (to : ∀ m i, i.progKeyPtr = acct s block Blk.core + 8 → Q m i) : Only Q (claimPool block) s := by
  have read : marketStatus (acct s block Blk.market) (acct s block Blk.pool + 88) s = .ok status s := by
    unfold knownMarket at known
    obtain ⟨x, _, h, k⟩ := bind_ok.mp known
    obtain rfl := (reads h).symm
    obtain ⟨_, _, -, k⟩ := bind_ok.mp k
    obtain ⟨rfl, -⟩ := pure_ok.mp k
    exact h
  obtain ⟨_, op⟩ := claimPool_runs b stack read fun q => by rw [q] at late; exact absurd late (by decide)
  refine op.1.only Q fun c m mem i e => ?_
  obtain ⟨q, mq, z⟩ := opening_goes (ps := [acct s block Blk.core]) (by simp) c m mem i e
  exact to mem i (List.mem_singleton.mp mq ▸ z)

/-- So does a withdrawal. -/
theorem withdraw_targets {Q : Calls} {block v dest amount : UInt64} (i : Input s block 13) (stack : 776 ≤ s.stackSp.toNat)
    (to : ∀ m i, i.progKeyPtr = role s block Blk.core + 8 → Q m i) : Only Q (withdraw block v dest amount) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have goes : Sends Q s 776 block Blk.core 7 := fun u m c hu _ key _ => to m c <| by
    have e : (block + 8 * Blk.core).toNat = block.toNat + 88 := plus (n := 88) (by simp; omega)
    have word : memReadU64 u (block + 8 * Blk.core) = role s block Blk.core :=
      read64_same (s := s) (t := { s with mem := u }) (by omega) fun x l _ => hu stack x (by omega)
    rw [key, word]
  unfold withdraw
  split
  · exact still
  refine only_bind still fun _ _ r1 => only_bind still fun _ _ r2 => only_bind still fun _ _ r3 => ?_
  obtain rfl := (reads r1).symm
  obtain rfl := (reads r2).symm
  obtain rfl := (reads r3).symm
  split
  · exact only_bind (positioned_sends goes) fun _ _ _ => still
  · exact only_bind (collateral_sends goes) fun _ _ _ => still

/-- A mint and a burn of shares call the program that the block names as the Token program. -/
theorem shares_targets {Q : Calls} {block tokens op amount : UInt64} (i : Input s block 13) (stack : 416 ≤ s.stackSp.toNat)
    (to : ∀ m c, c.progKeyPtr = role s block Blk.token + 8 → Q m c) : Only Q (changeShares block tokens op amount) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  exact shares_sends fun u m c hu _ key _ => to m c <| by
    have e : (block + 8 * Blk.token).toNat = block.toNat + 80 := plus (n := 80) (by simp; omega)
    have word : memReadU64 u (block + 8 * Blk.token) = role s block Blk.token :=
      read64_same (s := s) (t := { s with mem := u }) (by omega) fun x l _ => hu stack x (by omega)
    rw [key, word]

/-! ### The execution of a request to deposit -/

section
variable {way token v clock : UInt64} {z e : SvmState} {k : Nat} {js : List UInt64}

theorem returned_targets (a : LpDeposited.Asked room s arr) (f : LpDeposited.Front k room s arr way [3, 4, 7, 9] z)
    (tk : z.readU64 way = role s arr 11) (stack : 16 ≤ z.stackSp.toNat) (mem : 11 ∈ js) :
    Only (To s arr js) (returnAsset arr way (role s arr 14 + 88)) z := by
  unfold returnAsset
  refine only_bind still fun _ _ l1 => ?_
  obtain rfl := (reads l1).symm
  have back {escrow dest mint : UInt64} : Only (To s arr js) (giveAssetBack way escrow dest mint) z :=
    back_targets f.words tk stack (a.input.acc 1 (by decide)) (a.input.acc 14 (by decide)) fun _ _ key => ⟨11, mem, key⟩
  split <;>
  · refine only_bind still fun _ _ l1 => only_bind still fun _ _ l2 => only_bind still fun _ _ l3 => ?_
    obtain rfl := (reads l1).symm
    obtain rfl := (reads l2).symm
    obtain rfl := (reads l3).symm
    exact back

/-- The outcome of a priced request to deposit calls only Core and the Token program. -/
theorem bought_targets (a : LpDeposited.Asked room s arr) (f : LpDeposited.Front k room s arr way [3, 4, 7, 9] z)
    (tk : z.readU64 way = role s arr 11) (stack : 1720 ≤ z.stackSp.toNat) :
    Only (To s arr [11, 12]) (executeDeposit arr way (role s arr 14 + 88) v) z := by
  have i := a.input
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high; have w1 := f.words.low; have w2 := f.words.high
  have near8 {n : Nat} {y : SvmState} (r : Ran n s y) (j : UInt64) (l : j.toNat < 13) (lj : (j + 1).toNat < 21) :
      y.readU64 (arr + 8 + 8 * j) = role s arr (j + 1) :=
    ((LpTerminal.behind (i.keep r) (by decide)).2 j l).trans (i.same r _ lj)
  unfold executeDeposit
  refine only_bind still fun _ _ l1 => only_bind still fun _ _ l2 => only_bind still fun _ _ l3 => only_bind still fun _ _ l4 =>
    only_bind still fun _ _ l5 => only_bind still fun _ _ l6 => ?_
  obtain rfl := (reads l1).symm
  obtain rfl := (reads l2).symm
  obtain rfl := (reads l3).symm
  obtain rfl := (reads l4).symm
  obtain rfl := (reads l5).symm
  obtain rfl := (reads l6).symm
  dsimp only
  split
  · exact returned_targets a f tk (by omega) (by simp)
  refine only_bind still fun _ _ l1 => only_bind still fun _ _ l2 => only_bind still fun _ _ l3 => only_bind still fun _ _ l4 =>
    only_bind still fun _ _ l5 => only_bind still fun _ _ l6 => only_bind still fun _ _ l7 => only_bind still fun _ _ o1 =>
    only_bind still fun _ _ o2 => only_bind still fun _ z1 rec' => ?_
  obtain ⟨rfl, q⟩ := acc_ok.mp l1
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := acc_ok.mp l2
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := acc_ok.mp l3
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := acc_ok.mp l4
  obtain rfl := q.symm
  obtain rfl := (reads l5).symm
  obtain rfl := (reads l6).symm
  obtain rfl := (reads l7).symm
  obtain ⟨q, -⟩ := LpRedeemSteps.owed_ok o1
  obtain rfl := q.symm
  obtain ⟨q, -⟩ := LpRedeemSteps.owed_ok o2
  obtain rfl := q.symm
  have r1 := LpExecuteSteps.record_ran rec' f.words.pool_ f.words.request_ (i.acc 1 (by decide)) (i.acc 14 (by decide))
  have p1 := f.goes.ran.trans r1
  have q1 := r1.room; have q1' := r1.low
  have at' (j : UInt64) (l : j.toNat < 21) : z.readU64 (arr + 8 * j) = role s arr j := i.same f.goes.ran j l
  rw [at' 2 (by decide), at' 17 (by decide), at' 18 (by decide), at' 19 (by decide)]
  have sent (amount : UInt64) := LpFeeCalls.deposit_runs (amount := amount) (LpTerminal.block_of (LpTerminal.behind (i.keep p1) (by decide)).1) (i.acc 18 (by decide)) (by omega)
    (c := Placed (LpFeeCalls.deposits (acct z1 (arr + 8)) (role s arr 18) amount)) fun _ _ _ h => h
  refine only_bind ((sent _).1.only _ fun c m mem x e => ?_) fun _ z2 mv => ?_
  · obtain rfl := List.mem_singleton.mp m
    exact ⟨12, by simp, e.1.trans (congrArg (· + 8) (near8 p1 11 (by decide) (by decide)))⟩
  have r2 := ((sent _).2 _ _ mv).ran
  have p2 := p1.trans r2
  have q2 := r2.room; have q2' := r2.low
  refine only_bind still fun _ _ l1 => only_bind still fun _ _ l2 => only_bind still fun _ _ l3 => only_bind still fun _ _ l4 =>
    only_bind still fun _ _ l5 => only_bind still fun _ _ l6 => ?_
  obtain rfl := (reads l1).symm
  obtain rfl := (reads l2).symm
  obtain rfl := (reads l3).symm
  obtain rfl := (reads l4).symm
  obtain rfl := (reads l5).symm
  obtain rfl := (reads l6).symm
  have tk2 : z2.readU64 way = role s arr 11 := ((r1.trans r2).r64 (by omega) (by omega)).trans tk
  have minted {g n o : UInt64} {k : Unit → SolanaM Unit}
      (more : ∀ x t, Ran 416 z2 t → Only (To s arr [11, 12]) (k x) t) (ag : Account g) :
      Only (To s arr [11, 12]) (changeShares (arr + 8) g 7 n >>= k) z2 :=
    only_bind (shares_targets (LpTerminal.behind (i.keep p2) (by decide)).1 (by omega) fun _ _ key =>
      ⟨11, by simp, key.trans (congrArg (· + 8) (near8 p2 10 (by decide) (by decide)))⟩) fun x t e => more x t ((LpRedeemSteps.mint_runs (LpTerminal.block_of (LpTerminal.behind (i.keep p2) (by decide)).1) ag
      (by rw [show acct z2 (arr + 8) Blk.shareMint = role s arr 2 from near8 p2 1 (by decide) (by decide)]; exact i.acc 2 (by decide))
      (by omega)).2 x t e).ran
  refine minted (o := 0) (fun _ z3 r3 => ?_) (by
    split
    · exact i.acc 17 (by decide)
    · exact i.acc 19 (by decide))
  have q3 := r3.room; have q3' := r3.low
  refine only_bind still fun _ _ l1 => only_bind still fun _ _ l2 => only_bind still fun _ _ l3 => only_bind still fun _ _ l4 =>
    only_bind still fun _ _ l5 => ?_
  obtain rfl := (reads l1).symm
  obtain rfl := (reads l2).symm
  obtain rfl := (reads l3).symm
  obtain rfl := (reads l4).symm
  obtain rfl := (reads l5).symm
  exact only_bind (pay_targets ((r3.r64 (by omega) (by omega)).trans tk2) (by omega) (by omega) w2 fun _ _ key => ⟨11, by simp, key⟩)
    fun _ _ _ => still

end

/-- **An execution of a request to deposit** calls only Core and the Token program. -/
theorem deposit_targets {count : UInt64} (i : Input s arr 21)
    (own : Near s program) (stack : 8192 ≤ s.stackSp.toNat)
    (kind : s.readU8 (role s arr 14 + 88 + Req.kind) = 0) (spaced : Spaced room s arr 21) (lens : Lengths room s arr 21)
    (alone : count ≠ 21 → role s arr 20 = role s arr 14) (kp : KeyApart s arr 1 [2, 3, 4, 7, 9, 16, 17, 18, 19])
    (km : KeyApart s arr 3 [4, 7, 9]) (kf : KeyApart s arr 4 [3, 7, 9])
    (kr : KeyApart s arr 14 [1, 2, 3, 4, 7, 9, 16, 17, 18, 19]) : Only (To s arr [11, 12]) (executeLpRequest arr program count) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  rw [LpRequestSteps.request_split]
  refine only_bind still fun x e op => ?_
  obtain ⟨way, r, clock, priced⟩ := x
  obtain ⟨rfl, us, c, party⟩ := LpRequestSteps.opened_ok op i (by omega) own
  obtain ⟨a, f⟩ := LpDeposited.entered i stack op us c party kind spaced lens alone kp km kf kr
  have q := us.room; have q' := us.low
  have w0 := f.words.low; have w1 := party.high
  have tk : e.readU64 way = role s arr 11 := party.token.trans (i.same us.ran 11 (by decide))
  dsimp only
  split
  rotate_left
  · exact returned_targets a f.wide tk (by omega) (by simp)
  rw [LpExecuted.priced_split]
  have ie := i.keep us.ran
  have near8 (j : UInt64) (l : j.toNat < 13) (lj : (j + 1).toNat < 21) : acct e (arr + 8) j = role s arr (j + 1) :=
    ((LpTerminal.behind ie (by decide)).2 j l).trans (i.same us.ran _ lj)
  have core : acct e (arr + 8) Blk.core = role s arr 12 := near8 Blk.core (by decide) (by decide)
  obtain ⟨_, _, _, _, _, runs⟩ := LpDepositValue.valued_runs (clock := clock) (rq := role s arr 14 + 88) ie (by omega) fun y v al => by
    obtain ⟨-, -, ua⟩ := alloc_ok al (by decide) (by change 72 ≤ _; omega)
    rw [(us.trans ua).byte (near (i.acc 14 (by decide)) (by omega)).2 (by decide)]; exact kind
  refine only_bind (runs.1.only _ fun c' m mem x' e' => ?_) fun x z vl => only_bind still fun _ z' rv => ?_
  · obtain ⟨q, mq, z⟩ := (Goes.append (opening_goes (List.mem_singleton.mpr rfl)) (fees_goes (List.mem_singleton.mpr rfl))) c' m mem x' e'
    exact ⟨12, by simp, by rw [← core]; exact List.mem_singleton.mp mq ▸ z⟩
  obtain ⟨k0, fz, inside⟩ := LpDeposited.valued_front a f (by omega) vl
  have s1 := fz.goes.ran.room
  have fv := fz.values a (by omega) (by omega) rv
  have rz : Ran 3576 e z := by
    obtain ⟨y, r, -, -, u1, -, o, fe⟩ := runs.2 _ _ vl
    have fr : Ran 3104 r z := by
      rcases fe with ⟨-, rfl⟩ | ⟨-, -, -, c, -⟩
      · exact Ran.wide (Uses.refl _).ran (Nat.zero_le _)
      · exact c.ran
    exact (u1.ran.trans o.ran).trans fr
  have vals := values_ok rv (by omega) (by
    rw [show acct z (arr + 8) Blk.portfolio = role s arr 4 from
      ((LpTerminal.behind (i.keep fz.goes.ran) (by decide)).2 3 (by decide)).trans (i.same fz.goes.ran 4 (by decide))]
    exact i.acc 4 (by decide))
  have tk' : z'.readU64 way = role s arr 11 := by
    rw [vals.wrote.r64 (by omega) (by omega), rz.r64 (by omega) (by omega)]; exact tk
  rw [k0, ite_eq_left (by decide)]
  exact bought_targets a fv tk' (by have := fv.goes.ran.room; omega)

/-! ### The orphan and the redemption after the resolution -/

/-- **`RecoverOrphan` calls only Core.** -/
theorem recovery_targets (i : Input s arr 13) (stack : 8192 ≤ s.stackSp.toNat) (spaced : Spaced room s arr 13)
    (lens : Lengths room s arr 13) : Only (To s arr [11]) (recoverOrphan arr program) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have slot (j : UInt64) (l : j.toNat < 13) : Slots s arr 13 (role s arr j) := ⟨j, l, rfl⟩
  unfold recoverOrphan
  refine only_bind still fun v s0 al => only_bind still fun _ _ bw => only_bind still fun _ _ l1 =>
    only_bind still fun _ z1 pl => only_bind still fun _ z2 bb => only_bind still fun _ _ ro =>
    only_bind still fun _ _ l2 => only_bind still fun status _ km => only_bind still fun _ _ lt => ?_
  obtain ⟨ev, sv, us⟩ := alloc_ok al (by decide) (by change 72 ≤ _; omega)
  have n72 : PoolVal.block.toNat = 72 := rfl
  obtain rfl := (block_writable bw).symm
  obtain ⟨e1, e⟩ := acc_ok.mp l1
  obtain rfl := e.symm
  rw [e1, i.same us.ran Blk.pool (by decide)] at pl
  have q0 := us.room; have q0' := us.low
  obtain ⟨rfl, u1, -⟩ := pool_ok pl (by omega)
  have ua := us.trans u1
  have q1 := ua.room; have q1' := ua.low
  obtain ⟨u2, -, -, -, -, -, core⟩ := bindings_ok bb (LpTerminal.block_of (i.keep ua.ran)) (by omega)
  have ub := ua.trans u2
  have q2 := ub.room; have q2' := ub.low
  obtain rfl := (reads ro).symm
  obtain ⟨e2, e⟩ := acc_ok.mp l2
  obtain rfl := e.symm
  obtain rfl := (reads km).symm
  obtain ⟨late, e⟩ := require_ok.mp lt
  obtain rfl := e.symm
  have g1 : Stays 440 room (Slots s arr 13) s z2 :=
    .uses (housed_slots i spaced lens) ub ((setting_ok bb).trans ((setting_ok pl).trans (setting_ok al))) top
  have at2 (j : UInt64) (l : j.toNat < 13) : acct z2 arr j = role s arr j := i.same ub.ran j l
  have b2 := LpTerminal.block_of (i.keep ub.ran)
  rw [e2] at km
  have key2 : acct z2 arr Blk.core = role s arr 11 := at2 Blk.core (by decide)
  refine only_bind (claimed_targets b2 (by omega) (by rw [at2 Blk.pool (by decide)]; exact km) (of_decide_eq_true late)
    fun _ _ key => ⟨11, by simp, by rw [key, key2]⟩) fun _ z3 cl => ?_
  have o := claimed b2 (by omega) (by rw [at2 Blk.pool (by decide)]; exact km) (of_decide_eq_true late) cl
  have qo := o.ran.room
  have at3 (j : UInt64) (l : j.toNat < 13) : acct z3 arr j = role s arr j := i.same (ub.ran.trans o.ran) j l
  refine only_bind (settled_targets (b2.keep o.ran) (by omega) (by rw [at3 Blk.pool (by decide)])
    fun _ _ key => ⟨11, by simp, by rw [key, at3 Blk.core (by decide)]⟩) fun _ z4 sf => only_bind still fun _ z5 rv => ?_
  have g2 := g1.trans (.settled b2 g1.housed (fun j m => by rw [at2 j (used_small j m)]; exact slot j (used_small j m)) o
    (by rw [at2 Blk.pool (by decide)]; exact sf) (by omega))
  have q3 := g2.ran.room; have q3' := g2.ran.low
  have vals := values_ok rv (by omega) (by
    rw [show acct z4 arr Blk.portfolio = role s arr 3 from i.same g2.ran 3 (by decide)]; exact i.acc 3 (by decide))
  have g3 := g2.below vals.wrote (setting_ok rv) (by omega) top
  refine only_bind still fun amount _ l3 => only_bind still fun _ _ l4 => only_bind still fun _ z6 ct =>
    only_bind still fun _ _ l5 => ?_
  obtain rfl := (reads l3).symm
  obtain ⟨-, e⟩ := require_ok.mp l4
  obtain rfl := e.symm
  obtain ⟨-, e⟩ := acc_ok.mp l5
  obtain rfl := e.symm
  have g4 : Stays (440 + 3504) room (Slots s arr 13) s z6 := by
    unfold creditTreasury at ct
    obtain ⟨_, y1, r1, r2⟩ := bind_ok.mp ct
    steps [raise] at r1
    obtain ⟨-, rfl⟩ := r1
    obtain ⟨_, _, l, r3⟩ := bind_ok.mp r2
    obtain ⟨-, e4⟩ := load64_ok.mp l
    obtain rfl := e4.symm
    rw [store64_ok.mp r3]
    have g := g3.trans (.word (o := Pool.treasuryHeld) (v := z5.readU64 (role s arr 0 + 88 + Pool.treasuryHeld) + amount) g3.housed (slot 0 (by decide)) (by decide))
    exact g.trans (.word (o := Pool.treasuryAccrued) g.housed (slot 0 (by decide)) (by decide))
  have q4 := g4.ran.room
  exact only_bind (withdraw_targets (i.keep g4.ran) (by omega) fun _ _ key => ⟨11, by simp, key.trans (congrArg (· + 8) (i.same g4.ran Blk.core (by decide)))⟩) fun _ _ _ => still

/-- The end of `RedeemResolved`: the shares burn, and the withdrawal pays the holder. -/
theorem burnt_targets {k : Nat} {z : SvmState} {v dest shares pay : UInt64} (i : Input s arr 16) (g : Stays k room (Slots s arr 16) s z)
    (stack : 1200 ≤ z.stackSp.toNat) : Only (To s arr [11, 12]) (do
      tokenBurn (role s arr 11) (role s arr 14) (role s arr 2) (role s arr 0) shares
      SolanaM.require ((← loadU64 v PoolVal.ordinary) - (← supply (role s arr 2)) == shares) errAccounting
      withdraw (arr + 8) v dest pay) z := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high; have low := g.ran.low
  obtain ⟨ib, eb⟩ := LpTerminal.behind i (by decide)
  refine only_bind (burn_sends fun _ _ _ key _ => ⟨11, by simp, key⟩) fun _ z6 bn => only_bind still fun _ _ l9 =>
    only_bind still fun _ _ sp => only_bind still fun _ _ r3 => ?_
  have order := LpTerminal.burn_sent bn (by omega) (by omega) (i.acc 14 (by decide)) (i.acc 2 (by decide)) (i.acc 0 (by decide))
  have p6 := g.ran.trans order.ran
  have q6 := order.ran.room
  obtain rfl := (reads l9).symm
  obtain rfl := (reads sp).symm
  obtain ⟨-, e⟩ := require_ok.mp r3
  obtain rfl := e.symm
  exact withdraw_targets (ib.keep p6) (by omega) fun _ _ key => ⟨12, by simp,
    key.trans (congrArg (· + 8) ((ib.same p6 Blk.core (by decide)).trans (eb _ (by decide))))⟩

/-- **`RedeemResolved` calls only Core and the Token program.** -/
theorem resolved_targets (i : Input s arr 16) (stack : 8192 ≤ s.stackSp.toNat) (spaced : Spaced room s arr 16)
    (lens : Lengths room s arr 16) : Only (To s arr [11, 12]) (redeemResolved arr data program) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  obtain ⟨ib, eb⟩ := LpTerminal.behind i (by decide)
  have slot (j : UInt64) (l : j.toNat < 16) : Slots s arr 16 (role s arr j) := ⟨j, l, rfl⟩
  have slots (j : UInt64) (l : j.toNat < 13) : Slots s arr 16 (role s (arr + 8) j) := by
    rw [eb j l]; exact slot _ (by rw [show (j + 1).toNat = j.toNat + 1 from plus (n := 1) (by simp; omega)]; omega)
  unfold redeemResolved
  refine only_bind still fun p z1 ck => ?_
  obtain ⟨rfl, u, set, -, -, -, status, known, late⟩ := LpTerminal.redeemer_ok i ck (by omega)
  have q1 := u.room; have q1' := u.low
  have g1 : Stays 368 room (Slots s arr 16) s z1 := .uses (housed_slots i spaced lens) u set top
  have at1 (j : UInt64) (l : j.toNat < 13) : acct z1 (arr + 8) j = role s (arr + 8) j := ib.same u.ran j l
  have b1 := LpTerminal.block_of (ib.keep u.ran)
  have e0 : acct z1 (arr + 8) Blk.pool = role s arr 1 := (at1 _ (by decide)).trans (eb _ (by decide))
  have e2 : acct z1 (arr + 8) Blk.market = role s arr 3 := (at1 _ (by decide)).trans (eb _ (by decide))
  have e11 : acct z1 (arr + 8) Blk.core = role s arr 12 := (at1 _ (by decide)).trans (eb _ (by decide))
  refine only_bind (claimed_targets b1 (by omega) (by rw [e0, e2]; exact known) late fun _ _ key => ⟨12, by simp, by rw [key, e11]⟩)
    fun _ z2 cl => ?_
  have o := claimed b1 (by omega) (by rw [e0, e2]; exact known) late cl
  have qo := o.ran.room
  have at2 (j : UInt64) (l : j.toNat < 13) : acct z2 (arr + 8) j = acct z1 (arr + 8) j := b1.same o.ran l
  refine only_bind (settled_targets (b1.keep o.ran) (by omega) (by rw [at2 _ (by decide), e0])
    fun _ _ key => ⟨12, by simp, by rw [key, at2 _ (by decide), e11]⟩) fun _ z3 sf => ?_
  refine only_bind still fun _ _ l1 => only_bind still fun _ _ ms => only_bind still fun _ _ r1 =>
    only_bind still fun v z4 al => only_bind still fun _ z5 rv => only_bind still fun pay _ tp =>
    only_bind still fun holder _ l2 => only_bind still fun dest _ l3 => only_bind still fun mint _ l4 =>
    only_bind still fun _ _ l5 => only_bind still fun _ _ us' => only_bind still fun _ _ r2 =>
    only_bind still fun shares _ l6 => only_bind still fun _ _ l7 => only_bind still fun _ _ l8 => ?_
  have g3 := g1.trans (.settled b1 g1.housed (fun j m => by rw [at1 j (used_small j m)]; exact slots j (used_small j m)) o
    (by rw [e0]; exact sf) (by omega))
  obtain rfl := (reads l1).symm
  obtain rfl := (reads ms).symm
  obtain ⟨-, e⟩ := require_ok.mp r1
  obtain rfl := e.symm
  have q3 := g3.ran.room; have q3' := g3.ran.low
  obtain ⟨ev, sv, us⟩ := alloc_ok al (by decide) (by change 72 ≤ _; omega)
  have n72 : PoolVal.block.toNat = 72 := rfl
  have g4 := g3.trans (.uses g3.housed us (setting_ok al) (by omega))
  have q4 := g4.ran.room; have q4' := g4.ran.low
  have vals := values_ok rv (by omega) (by
    rw [show acct z4 (arr + 8) Blk.portfolio = role s (arr + 8) 3 from ib.same g4.ran 3 (by decide)]; exact ib.acc 3 (by decide))
  have g5 := g4.below vals.wrote (setting_ok rv) (by omega) top
  have q5 := g5.ran.room; have q5' := g5.ran.low
  obtain rfl := (reads tp).symm
  obtain ⟨e1, e⟩ := acc_ok.mp l2
  obtain rfl := e.symm
  obtain ⟨-, e⟩ := acc_ok.mp l3
  obtain rfl := e.symm
  obtain ⟨e3, e⟩ := acc_ok.mp l4
  obtain rfl := e.symm
  obtain ⟨-, e⟩ := acc_ok.mp l5
  obtain rfl := e.symm
  obtain rfl := (LpSteps.usable_ok us').1.symm
  obtain ⟨-, e⟩ := require_ok.mp r2
  obtain rfl := e.symm
  obtain rfl := (reads l6).symm
  obtain ⟨e7, e⟩ := acc_ok.mp l7
  obtain rfl := e.symm
  obtain ⟨e8, e⟩ := acc_ok.mp l8
  obtain rfl := e.symm
  have at5 (j : UInt64) (l : j.toNat < 16) : z5.readU64 (arr + 8 * j) = role s arr j := i.same g5.ran j l
  rw [e1, e3, e7, e8, at5 0 (by decide), at5 2 (by decide), at5 11 (by decide), at5 14 (by decide)]
  exact burnt_targets i g5 (by omega)

/-! ### The requests -/

section
variable {Q : Calls} {f : UInt64 → UInt64} {b data : UInt64} {z : SvmState} {m : List UInt64}

theorem request_targets (n : Note f b z m) (m4 : Ask.system ∈ m) (stack : 232 ≤ z.stackSp.toNat)
    (to : ∀ m i, i.progKeyPtr = f Ask.system + 8 → Q m i) : Only Q (createRequest b) z := by
  unfold createRequest
  refine only_bind still fun _ _ al => only_bind still fun _ _ l1 => only_bind still fun _ _ l2 => only_bind still fun _ _ l3 => ?_
  obtain ⟨-, -, us⟩ := alloc_ok al (by decide) stack
  obtain rfl := (reads l1).symm
  obtain rfl := (reads l2).symm
  obtain ⟨rfl, e⟩ := load64_ok.mp l3
  obtain rfl := e.symm
  rw [((n.ran us.ran).words _ m4).2]
  iterate 7 refine only_bind still fun _ _ _ => ?_
  exact create_targets to

instance (a b c : UInt64) : Silent (fundTarget a b c) := by silent [fundTarget]
instance (d : UInt64) : Silent (redeemFund d) := by silent [redeemFund]
instance (d : UInt64) : Silent (lotFund d) := by silent [lotFund]

theorem lot_targets {p lot fund : UInt64} {bump : UInt8} (n : Note f b z m) (m4 : Ask.system ∈ m) (stack : 232 ≤ z.stackSp.toNat)
    (to : ∀ m i, i.progKeyPtr = f Ask.system + 8 → Q m i) : Only Q (reserveLot b p lot fund bump) z := by
  unfold reserveLot
  refine only_bind still fun _ _ al => only_bind still fun _ _ l1 => only_bind still fun _ _ l2 => ?_
  obtain ⟨-, -, us⟩ := alloc_ok al (by decide) stack
  obtain rfl := (reads l1).symm
  obtain ⟨rfl, e⟩ := load64_ok.mp l2
  obtain rfl := e.symm
  rw [((n.ran us.ran).words _ m4).2]
  iterate 6 refine only_bind still fun _ _ _ => ?_
  refine only_bind (create_targets to) fun _ _ _ => ?_
  dsimp only
  iterate 8 refine only_bind still fun _ _ _ => ?_
  exact still

end

instance (arr data b : UInt64) : Silent (depositNotes arr data b) := by silent [depositNotes]
instance (arr data program : UInt64) : Silent (depositHead arr data program) := by silent [depositHead]
instance (arr data w b : UInt64) : Silent (redeemNotes arr data w b) := by silent [redeemNotes]
instance (arr : UInt64) (c : Bool) : Silent (lotWritable arr c) := by
  unfold lotWritable; split <;> infer_instance
instance (arr data program : UInt64) : Silent (redeemHead arr data program) := by silent [redeemHead]

theorem deposit_parts (arr data program : UInt64) : requestDeposit arr data program = (do
    let x ← depositHead arr data program
    depositEnd arr data x.1 x.2) := by
  rw [LpAsked.deposit_split]
  unfold depositHead
  simp only [bind_assoc, pure_bind]

theorem redeem_parts (arr data program : UInt64) : requestRedeem arr data program = (do
    let x ← redeemHead arr data program
    redeemOpen arr data x.1 x.2.1 (!(x.2.2 &&& flagNoLock == 0))
    redeemEnd arr data x.2.1) := by
  rw [LpAsked.redeem_split]
  unfold redeemHead LpAsked.redeemRest
  simp only [bind_assoc, pure_bind]

/-- **`RequestDeposit` calls only the System program and the Token program.** -/
theorem ask_deposit_targets (i : Input s arr 11) (own : Near s program) (stack : 4096 ≤ s.stackSp.toNat)
    (run : requestDeposit arr data program s = .ok () t) (spaced : Spaced room s arr 11)
    (lens : Lengths room s arr 11) (kp : KeyApart s arr 1 [0, 3, 5]) (kq : KeyApart s arr 1 [4]) :
    Only (To s arr [9, 10]) (requestDeposit arr data program) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  obtain ⟨isPool, token, free, said, b, y, told, g, hd, -⟩ := LpAsked.deposit_prepared i stack run
  rw [deposit_parts]
  refine only_bind still fun x y' e => ?_
  rw [hd] at e; cases e
  have sl (j : UInt64) (l : j.toNat < 11) : Slots s arr 11 (role s arr j) := ⟨j, l, rfl⟩
  let V := LpPassing.Opens s arr 1 [0, 3, 4, 5]
  have v (j : UInt64) (m : j ∈ [(0 : UInt64), 3, 4, 5]) : V (role s arr j) := .inr ⟨j, m, rfl⟩
  have sub : ∀ x, V x → Slots s arr 11 x := by
    rintro x (rfl | ⟨j, m, rfl⟩)
    · exact sl 1 (by decide)
    · exact sl j (LpTerminal.small (n := 11) rfl j m)
  have p0 : LpPassing.Goes 600 room (Slots s arr 11) V (role s arr 1) s y :=
    .uses g.uses g.setting (housed_slots i spaced lens) top (i.acc 1 (by decide))
  unfold depositEnd
  refine only_bind still fun _ _ l1 => only_bind still fun _ y1 rs => only_bind still fun _ _ l2 => only_bind still fun _ _ l3 =>
    only_bind still fun _ _ l4 => ?_
  obtain rfl := (reads l1).symm
  obtain rfl := (reads l2).symm
  obtain rfl := (reads l3).symm
  obtain rfl := (reads l4).symm
  have g1 : LpPassing.Goes 0 room (Slots s arr 11) V (role s arr 1) y y1 :=
    LpAsked.raised rs p0.lets.housed (sl 1 (by decide)) (.inl rfl) (by decide) fun q h => by
      unfold LpPassing.Kept at h; rw [show Pool.pendingDepositQuote.toNat = 560 from rfl]; omega
  have p1 := p0.trans g1 sub
  have note1 := g.note.ran g1.ran
  have r1 := p1.ran.room; have r1' := p1.ran.low
  have nm1 (j : UInt64) (l : j.toNat < 11) : readPubkey y1 (role s arr j + 8) = LpBank.nameOf s arr j := p1.lets.names _ (sl j l)
  refine only_bind (request_targets note1 (by simp [noted]) (by omega) fun _ _ key => ⟨10, by simp, key⟩) fun _ y2 cr => ?_
  obtain ⟨g2, -⟩ := LpAsked.request_opened (p := role s arr 1) (V := V) cr note1 (by simp [noted]) (by simp [noted]) (by simp [noted])
    (by simp [noted]) (by omega) (by omega)
    ⟨Nat.le_trans r1' own.1, own.2⟩ p1.lets.housed (sl 0 (by decide)) (sl 4 (by decide)) (v 0 (by simp)) (v 4 (by simp))
    (sl 1 (by decide)) sub (by
      rw [nm1 1 (by decide), ← LpAsked.asks_user, nm1 0 (by decide)]; exact kp 0 (by simp)) (by
      rw [nm1 1 (by decide), ← LpAsked.asks_request, nm1 4 (by decide)]; exact kq 4 (by simp))
  have p2 := p1.trans g2 sub
  refine only_bind still fun _ _ l1 => ?_
  obtain ⟨rfl, e⟩ := acc_ok.mp l1
  obtain rfl := e.symm
  rw [i.same p2.ran 9 (by decide)]
  iterate 4 refine only_bind still fun _ _ _ => ?_
  exact only_bind (transfer_sends fun _ _ _ key _ => ⟨9, by simp, key⟩) fun _ _ _ => still

/-- **`RequestRedeem` calls only the System program and the Token program.** -/
theorem ask_redeem_targets (i : Input s arr 11) (own : Near s program) (stack : 4096 ≤ s.stackSp.toNat)
    (run : requestRedeem arr data program s = .ok () t) (spaced : Spaced room s arr 11)
    (lens : Lengths room s arr 11) (kp : KeyApart s arr 1 [0, 3, 5]) (kq : KeyApart s arr 1 [4, 10])
    (lot : ¬ LpAsked.Lotless s data → KeyApart s arr 10 [0, 3, 4, 5] ∧ LpAsked.Zeroes room s arr program 11 9 10) :
    Only (To s arr [8, 9]) (requestRedeem arr data program) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  obtain ⟨isPool, sys, token, free, said, b, y, w, told, g, hd, -, -⟩ := LpAsked.redeem_prepared i stack run
  rw [redeem_parts]
  refine only_bind still fun x y' e => ?_
  rw [hd] at e; cases e
  dsimp only
  have g0 : Stage s (asks s arr 9 6 5 program said) b room (Slots s arr 11) (LpPassing.Opens s arr 1 [0, 4]) (role s arr 1) 600 y noted :=
    ⟨.uses g.uses g.setting (housed_slots i spaced lens) top (i.acc 1 (by decide)), .none g.uses.calls, g.note, g.top⟩
  have k0 : LpBank.nameOf s arr 1 ≠ LpBank.nameOf s arr 0 := kp 0 (by simp)
  have k4 : LpBank.nameOf s arr 1 ≠ LpBank.nameOf s arr 4 := kq 4 (by simp)
  have sub := LpAsked.opens_slots (s := s) (arr := arr) (n := 11) (js := [0, 4]) (by decide) rfl
  have to : ∀ (m : UInt64 → UInt8) (c : CpiInvocation), c.progKeyPtr = asks s arr 9 6 5 program said Ask.system + 8 →
      To s arr [8, 9] m c := fun _ _ key => ⟨9, by simp, key⟩
  suffices opened : Only (To s arr [8, 9]) (redeemOpen arr data (role s arr 1 + 88) b
      (!((s.readU8 (data + 17)).toUInt64 &&& flagNoLock == 0))) y ∧
      ∀ w, redeemOpen arr data (role s arr 1 + 88) b (!((s.readU8 (data + 17)).toUInt64 &&& flagNoLock == 0)) y = .ok () w →
        ∃ k, Ran k s w by
    refine only_bind opened.1 fun _ w op => ?_
    obtain ⟨_, r⟩ := opened.2 w op
    unfold redeemEnd
    refine only_bind still fun _ _ l1 => only_bind still fun _ _ l2 => ?_
    obtain rfl := (reads l1).symm
    obtain ⟨rfl, e⟩ := acc_ok.mp l2
    obtain rfl := e.symm
    rw [i.same r 8 (by decide)]
    iterate 4 refine only_bind still fun _ _ _ => ?_
    exact only_bind (transfer_sends fun _ _ _ key _ => ⟨8, by simp, key⟩) fun _ _ _ => still
  unfold redeemOpen
  by_cases c : (!((s.readU8 (data + 17)).toUInt64 &&& flagNoLock == 0)) = true
  · rw [ite_eq_left c]
    refine ⟨?_, fun w op => ⟨_, (LpAsked.unlotted_opened g0 i own (by omega) k0 k4 op).goes.ran⟩⟩
    unfold openWithoutLot
    refine only_bind still fun _ _ l1 => only_bind still fun _ _ rs => only_bind still fun _ _ l2 => only_bind still fun _ _ l3 =>
      only_bind still fun _ _ l4 => only_bind still fun _ z st => ?_
    obtain rfl := (reads l1).symm
    have g := LpAsked.shares_pending g0 rfl rs
    obtain rfl := (reads l2).symm
    obtain rfl := (reads l3).symm
    obtain rfl := (reads l4).symm
    have g := g.put st rfl ⟨1, by decide, rfl⟩ sub
    have q := g.goes.ran.room
    exact request_targets g.note (by simp [noted]) (by omega) to
  · rw [ite_eq_right c]
    obtain ⟨apart, zero⟩ := lot c
    have e10 : y.readU64 (arr + 8 * 10) = role s arr 10 := i.same g.uses.ran 10 (by decide)
    refine ⟨only_bind still fun _ _ l => ?_, fun w op => ?_⟩
    rotate_left
    · have op := LpPassing.past_acc op
      rw [e10] at op
      exact ⟨_, (LpAsked.lotted_opened g0 g.uses i spaced own (by omega) k0 k4 (kq 10 (by simp))
        (fun j m => apart j (by simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢; rcases m with rfl | rfl <;> simp))
        sys zero op).2.1.goes.ran⟩
    obtain ⟨rfl, e⟩ := acc_ok.mp l
    obtain rfl := e.symm
    rw [e10]
    have nr := (near (s := s) (i.acc 10 (by decide)) top).1
    have r := g0.goes.ran.room; have r' := g0.goes.ran.low
    unfold openWithLot
    refine only_bind still fun bump _ nl => only_bind still fun _ _ l1 => only_bind still fun _ _ rs => only_bind still fun _ _ l2 =>
      only_bind still fun _ _ l3 => only_bind still fun _ _ l4 => only_bind still fun _ _ l5 => only_bind still fun _ _ l6 =>
      only_bind still fun _ z st => ?_
    obtain ⟨us, -⟩ := LpAsked.lot_free nl ⟨Nat.le_trans r' nr.1, nr.2⟩ (by omega)
    have g := g0.step (.uses us (setting_ok nl) g0.goes.lets.housed (by omega) (i.acc 1 (by decide))) sub (.none us.calls)
    obtain rfl := (reads l1).symm
    have g := LpAsked.shares_pending g rfl rs
    obtain rfl := (reads l2).symm
    obtain rfl := (reads l3).symm
    obtain rfl := (reads l4).symm
    obtain rfl := (reads l5).symm
    obtain rfl := (reads l6).symm
    have g := g.put st rfl ⟨1, by decide, rfl⟩ sub
    have q := g.goes.ran.room
    refine only_bind (request_targets g.note (by simp [noted]) (by omega) to) fun _ _ cr => ?_
    have g := LpAsked.redeem_created g i own rfl (by simp) (by simp) (by omega) k0 k4 cr
    have q := g.goes.ran.room
    exact lot_targets g.note (by simp [noted]) (by omega) to

/-! ### The start of a market -/

section
open PerpUpG0004.CallFrame PerpUpG0004.GraduationMoney PerpUpG0004.EntryProofs PerpUpG0004.ReservationProofs

variable {u v : SvmState} {ctx values clock : UInt64} {k k' : Nat}

/-- The places of the programs that `graduate` calls: the System program, the Token program, Core, the price adapter, the matcher and
    the Curve. -/
def six : List UInt64 := [2, 3, 4, 5, 6, 23]

/-- A state `u` of a run of `graduate` that began in `s`, with room for `k` more bytes of stack: the list names the same accounts. -/
structure Here (s : SvmState) (arr ctx : UInt64) (k : Nat) (u : SvmState) : Prop where
  blocks : Blocks u ctx arr
  accounts : Accounts u arr
  same : ∀ i : UInt64, i.toNat < 30 → u.readU64 (arr + 8 * i) = role s arr i
  left : k ≤ u.stackSp.toNat

theorem Here.on {L : UInt64 → Prop} (h : Here s arr ctx (k' + k) u) (f : Frame L k' u v) : Here s arr ctx k v :=
  ⟨h.blocks.keep f, h.accounts.keep f, fun i l => (h.accounts.same f i l).trans (h.same i l), by have := f.room; have := h.left; omega⟩

theorem Here.less (h : Here s arr ctx k u) (l : k' ≤ k) : Here s arr ctx k' u := ⟨h.blocks, h.accounts, h.same, Nat.le_trans l h.left⟩

/-- A call to the program at the place `j` of the list. -/
theorem Here.sends {j : UInt64} {op : UInt8} {n : Nat} (h : Here s arr ctx k u) (m : j ∈ six) (l : j.toNat < 30) (r : n ≤ k) :
    Sends (To s arr six) u n arr j op := fun w _ _ hu _ key _ => ⟨j, m, by
  have a := slot h.accounts.input j l
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have word : memReadU64 w (arr + 8 * j) = role u arr j :=
    read64_same (s := u) (t := { u with mem := w }) (by omega) fun x l _ => hu (Nat.le_trans r h.left) x (by omega)
  rw [key, word, show role u arr j = role s arr j from h.same j l]⟩

theorem signed_targets {target size owner seeds : UInt64} (h : Here s arr ctx k u) :
    Only (To s arr six) (createSigned ctx target size owner seeds) u := by
  unfold createSigned fundAddress
  refine only_bind still fun _ _ l1 => only_bind still fun _ _ l2 => only_bind still fun _ _ l3 => ?_
  obtain ⟨e, q⟩ := load64_ok.mp l1
  obtain rfl := q.symm
  obtain rfl := (e.trans h.blocks.list).symm
  obtain rfl := (reads l2).symm
  obtain ⟨e, q⟩ := GraduationProofs.acc_ok.mp l3
  obtain rfl := q.symm
  obtain rfl := e.trans (h.same 2 (by decide))
  iterate 3 refine only_bind still fun _ _ _ => ?_
  have to : ∀ (m : UInt64 → UInt8) (i : CpiInvocation), i.progKeyPtr = role s arr 2 + 8 → To s arr six m i :=
    fun _ _ key => ⟨2, by simp [six], key⟩
  refine only_bind (only_bind still fun held _ _ => ?_) fun _ _ _ => only_bind (allocate_sends fun m i _ key _ => to m i key) fun _ _ _ =>
    assign_sends fun m i _ key _ => to m i key
  split
  · exact system_transfer_sends fun m i _ key _ => to m i key
  · exact still

/-- A block for seeds is taken from the stack and filled. -/
theorem Here.seeds {block : UInt64} {v0 : SvmState} (h : Here s arr ctx (184 + k) u) (al : stackAlloc seedBlock u = .ok block v0)
    (w : block.toNat + 184 < 2 ^ 64 → Wrote block.toNat 184 v0 v) (hh : settingOf v = settingOf v0) : Here s arr ctx k v := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top := h.blocks.top; have left := h.left
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (show seedBlock.toNat ≤ _ by rw [seed_block]; omega)
  rw [seed_block] at e us
  exact h.on (Frame.of_uses (K := fun _ => False) (us.wrote (w (by omega)) (by omega)) (hh.trans (setting_ok al)) top)

theorem Here.block {block : UInt64} {v0 : SvmState} (h : Here s arr ctx (184 + k) u) (al : stackAlloc seedBlock u = .ok block v0) :
    Here s arr ctx k v0 ∧ block.toNat + 184 < 2 ^ 64 := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top := h.blocks.top; have left := h.left
  obtain ⟨e, -, -⟩ := alloc_ok al (by decide) (show seedBlock.toNat ≤ _ by rw [seed_block]; omega)
  rw [seed_block] at e
  exact ⟨h.seeds al (fun _ => ⟨fun _ _ => rfl, rfl, rfl⟩) rfl, by omega⟩

theorem token_targets {target mint bump : UInt64} {tag : UInt32} (h : Here s arr ctx (184 + k) u) :
    Only (To s arr six) (createToken ctx target mint tag bump) u := by
  unfold createToken
  refine only_bind still fun _ v0 al => only_bind still fun _ _ l1 => ?_
  obtain ⟨h0, fit⟩ := h.block al
  obtain ⟨e, q⟩ := load64_ok.mp l1
  obtain rfl := q.symm
  obtain rfl := (e.trans h0.blocks.list).symm
  refine only_bind still fun _ _ l2 => ?_
  obtain ⟨e, q⟩ := GraduationProofs.acc_ok.mp l2
  obtain rfl := q.symm
  obtain rfl := e.trans (h0.same 3 (by decide))
  refine only_bind still fun _ v1 sg => ?_
  refine only_bind (signed_targets (h.seeds al (fun w => (owned_signer_wrote sg (by omega)).wide (Nat.le_refl _) (by omega)) (setting_ok sg)))
    fun _ _ _ => only_bind still fun _ _ _ => ?_
  exact initialize_sends fun _ _ _ key _ => ⟨3, by simp [six], key⟩

theorem pool_targets {target : UInt64} (h : Here s arr ctx (184 + k) u) : Only (To s arr six) (createPool ctx target) u := by
  unfold createPool
  refine only_bind still fun _ v0 al => only_bind still fun _ _ l1 => only_bind still fun _ _ sg => ?_
  obtain ⟨-, fit⟩ := h.block al
  obtain rfl := (reads l1).symm
  exact signed_targets (h.seeds al (fun w => (pool_signer_wrote sg (by omega)).wide (Nat.le_refl _) (by omega)) (setting_ok sg))

theorem adapter_targets {target : UInt64} (h : Here s arr ctx (184 + k) u) : Only (To s arr six) (createAdapter ctx target) u := by
  unfold createAdapter
  refine only_bind still fun _ v0 al => only_bind still fun _ _ l1 => only_bind still fun _ _ l2 => only_bind still fun _ _ sd =>
    only_bind still fun _ _ sg => ?_
  obtain ⟨-, fit⟩ := h.block al
  obtain rfl := (reads l1).symm
  obtain rfl := (reads l2).symm
  exact signed_targets (h.seeds al (fun w => ((numbered_seeds_wrote sd (by omega)).also
    (signer_for_wrote sg (by decide) (by omega)).1).wide (Nat.le_refl _) (by omega)) ((setting_ok sg).trans (setting_ok sd)))

theorem portfolio_targets {target : UInt64} (h : Here s arr ctx (184 + k) u) : Only (To s arr six) (createPortfolio ctx target) u := by
  unfold createPortfolio
  refine only_bind still fun _ v0 al => only_bind still fun _ _ l1 => only_bind still fun _ _ l2 => only_bind still fun _ _ sg => ?_
  obtain ⟨-, fit⟩ := h.block al
  obtain rfl := (reads l1).symm
  obtain rfl := (reads l2).symm
  exact signed_targets (h.seeds al (fun w => (owned_signer_wrote sg (by omega)).wide (Nat.le_refl _) (by omega)) (setting_ok sg))

theorem matcher_targets {target : UInt64} (h : Here s arr ctx (184 + k) u) : Only (To s arr six) (createMatcher ctx target) u := by
  unfold createMatcher
  refine only_bind still fun _ v0 al => only_bind still fun _ _ l1 => only_bind still fun _ _ l2 => only_bind still fun _ _ sd =>
    only_bind still fun _ _ sg => ?_
  obtain ⟨-, fit⟩ := h.block al
  obtain rfl := (reads l1).symm
  obtain rfl := (reads l2).symm
  exact signed_targets (h.seeds al (fun w => (matcher_seeds_wrote sd w).also
    ((signer_for_wrote sg (by decide) (by omega)).1.wide (Nat.le_refl _) (by omega))) ((setting_ok sg).trans (setting_ok sd)))

/-- The nine creations. -/
theorem accounts_targets (h : Here s arr ctx 10000 u) : Only (To s arr six) (createAccounts ctx) u := by
  have go {k j : Nat} {m : SolanaM Unit} {g : SolanaM Unit} {x : SvmState} (now : Here s arr ctx (j + k) x) (one : Only (To s arr six) m x)
      (step : ∀ y, m x = .ok () y → ∃ L, Frame L j x y) (rest : ∀ y, Here s arr ctx k y → Only (To s arr six) g y) :
      Only (To s arr six) (m >>= fun _ => g) x :=
    only_bind one fun _ y e => (step y e).elim fun _ f => rest y (now.on f)
  unfold createAccounts
  refine only_bind still fun _ _ l1 => ?_
  obtain ⟨e, q⟩ := load64_ok.mp l1
  obtain rfl := q.symm
  obtain rfl := (e.trans h.blocks.list).symm
  refine only_bind still fun quote _ l2 => ?_
  obtain ⟨qe, q⟩ := GraduationProofs.acc_ok.mp l2
  obtain rfl := q.symm
  replace qe := qe.trans (h.same 7 (by decide))
  refine only_bind still fun _ _ l => ?_
  obtain ⟨e1, q⟩ := GraduationProofs.acc_ok.mp l
  obtain rfl := q.symm
  refine go (k := 9336) (j := 664) h (pool_targets (h.less (k' := 184 + 0) (by decide)))
    (fun _ m => ⟨_, create_pool_frame (j := 1) h.blocks h.accounts (Nat.le_trans (by decide) h.left) (by decide) e1 m⟩) fun y h => ?_
  refine only_bind still fun _ _ l => ?_
  obtain ⟨e1, q⟩ := GraduationProofs.acc_ok.mp l
  obtain rfl := q.symm
  refine go (k := 8672) (j := 664) h (adapter_targets (h.less (k' := 184 + 0) (by decide)))
    (fun _ m => ⟨_, create_adapter_frame (j := 14) h.blocks h.accounts (Nat.le_trans (by decide) h.left) (by decide) e1 m⟩) fun y h => ?_
  refine only_bind still fun _ _ l => ?_
  obtain ⟨e1, q⟩ := GraduationProofs.acc_ok.mp l
  obtain rfl := q.symm
  refine go (k := 8008) (j := 664) h (portfolio_targets (h.less (k' := 184 + 0) (by decide)))
    (fun _ m => ⟨_, create_portfolio_frame (j := 15) h.blocks h.accounts (Nat.le_trans (by decide) h.left) (by decide) e1 m⟩) fun y h => ?_
  refine only_bind still fun _ _ l => ?_
  obtain ⟨e1, q⟩ := GraduationProofs.acc_ok.mp l
  obtain rfl := q.symm
  refine go (k := 7344) (j := 664) h (matcher_targets (h.less (k' := 184 + 0) (by decide)))
    (fun _ m => ⟨_, create_matcher_frame (j := 16) h.blocks h.accounts (Nat.le_trans (by decide) h.left) (by decide) e1 m⟩) fun y h => ?_
  refine only_bind still fun _ _ l => ?_
  obtain ⟨e1, q⟩ := GraduationProofs.acc_ok.mp l
  obtain rfl := q.symm
  refine go (k := 6456) (j := 888) h (token_targets (h.less (k' := 184 + 0) (by decide)))
    (fun _ m => ⟨_, (create_token_guard (j := 8) (k := 7) h.blocks h.accounts (Nat.le_trans (by decide) h.left) (by decide) (by decide) e1
      (qe.trans (h.same 7 (by decide)).symm) m).frame⟩) fun y h => ?_
  refine only_bind still fun _ _ l => ?_
  obtain ⟨e1, q⟩ := GraduationProofs.acc_ok.mp l
  obtain rfl := q.symm
  refine go (k := 5568) (j := 888) h (token_targets (h.less (k' := 184 + 0) (by decide)))
    (fun _ m => ⟨_, (create_token_guard (j := 21) (k := 7) h.blocks h.accounts (Nat.le_trans (by decide) h.left) (by decide) (by decide) e1
      (qe.trans (h.same 7 (by decide)).symm) m).frame⟩) fun y h => ?_
  refine only_bind still fun _ _ l => only_bind still fun _ _ l' => ?_
  obtain ⟨e1, q⟩ := GraduationProofs.acc_ok.mp l
  obtain rfl := q.symm
  obtain ⟨e2, q⟩ := GraduationProofs.acc_ok.mp l'
  obtain rfl := q.symm
  refine go (k := 4680) (j := 888) h (token_targets (h.less (k' := 184 + 0) (by decide)))
    (fun _ m => ⟨_, (create_token_guard (j := 22) (k := 9) h.blocks h.accounts (Nat.le_trans (by decide) h.left) (by decide) (by decide) e1
      e2 m).frame⟩) fun y h => ?_
  refine only_bind still fun _ _ l => ?_
  obtain ⟨e1, q⟩ := GraduationProofs.acc_ok.mp l
  obtain rfl := q.symm
  refine go (k := 3792) (j := 888) h (token_targets (h.less (k' := 184 + 0) (by decide)))
    (fun _ m => ⟨_, (create_token_guard (j := 17) (k := 7) h.blocks h.accounts (Nat.le_trans (by decide) h.left) (by decide) (by decide) e1
      (qe.trans (h.same 7 (by decide)).symm) m).frame⟩) fun y h => ?_
  exact only_bind still fun _ _ l => by
    obtain ⟨-, q⟩ := GraduationProofs.acc_ok.mp l
    obtain rfl := q.symm
    exact token_targets (h.less (k' := 184 + 0) (by decide))

/-- A deposit names the list by the block. -/
theorem callDeposit_targets {target source amount : UInt64} {op : UInt8} (h : Here s arr ctx 744 u) :
    Only (To s arr six) (callDeposit ctx target source op amount) u :=
  deposit_sends fun w a hu e => by
    have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
    have b := h.blocks; have h1 := b.low; have h2 := b.high; have l := b.list
    have e0 : ctx + Ctx.list = ctx := UInt64.add_zero ctx
    rw [e0] at l e
    have word : memReadU64 w ctx = u.readU64 ctx :=
      read64_same (s := u) (t := { u with mem := w }) (by omega) fun x l _ => hu h.left x (by omega)
    obtain rfl : arr = a := (e.trans (word.trans l)).symm
    exact h.sends (by simp [six]) (by decide) (Nat.le_refl _)

instance (a c : UInt64) : Silent (checkReceived a c) := by silent [checkReceived]
instance (c a v : UInt64) : Silent (checkDeposited c a v) := by silent [checkDeposited]

/-- **`Graduate` calls only the six programs whose names it has compared.** -/
theorem graduate_targets (e : Laid s arr) :
    Only (To s arr six) (graduate arr data program) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top := e.top; have room := e.room
  have alow := e.accounts.input.low
  have ahigh := e.accounts.input.high
  rw [graduate_split, handover_split]
  simp only [bind_assoc, pure_bind]
  refine only_bind still fun r m first => ?_
  obtain ⟨ctx, values, clock, c'⟩ := r
  have k := checked_layout e first
  have k1 := k.block; have k2 := k.under; have k3 := k.below; have k4 := k.uses.room; have k5 := k.uses.low
  have fm : Frame (fun _ => False) 3000 s m := Frame.of_uses k.uses k.setting top
  have bm : Blocks m ctx arr := ⟨by omega, by omega, by omega, by
    rw [show ctx + Ctx.list = ctx from UInt64.add_zero _]; exact k.list⟩
  have hm : Here s arr ctx 110000 m := ⟨bm, e.accounts.keep fm, fun i l => e.accounts.same fm i l, by omega⟩
  dsimp only
  have calling : Only (To s arr six) (toCall arr ctx) m := by
    unfold toCall
    refine only_bind (accounts_targets (hm.less (by decide))) fun _ v1 m1 => ?_
    have h1 : Here s arr ctx 100000 v1 := (hm.less (k' := 7096 + 100000) (by decide)).on
      (create_accounts_guard hm.blocks hm.accounts (Nat.le_trans (by decide) hm.left) m1).frame
    refine only_bind still fun _ _ l1 => ?_
    obtain rfl := (reads l1).symm
    refine only_bind (init_adapter_sends (h1.sends (by simp [six]) (by decide) (by decide))) fun _ v2 m2 => ?_
    have h2 : Here s arr ctx 90000 v2 := (h1.less (k' := 800 + 90000) (by decide)).on
      (init_adapter_guard h1.blocks h1.accounts (Nat.le_trans (by decide) h1.left) m2).frame
    refine only_bind (record_sends (h2.sends (by simp [six]) (by decide) (by decide))) fun _ v3 m3 => ?_
    have h3 : Here s arr ctx 80000 v3 := (h2.less (k' := 256 + 80000) (by decide)).on
      (record_guard h2.blocks h2.accounts (Nat.le_trans (by decide) h2.left) m3).frame
    exact only_bind (crank_sends (h3.sends (by simp [six]) (by decide) (by decide))) fun _ _ _ => still
  refine only_bind calling fun c n calls => ?_
  obtain ⟨f1, -⟩ := to_call_guard hm.blocks hm.accounts (Nat.le_trans (by decide) hm.left) calls
  have hn : Here s arr ctx 100000 n := (hm.less (k' := 8664 + 100000) (by decide)).on f1.frame
  refine only_bind (handover_sends (hn.sends (by simp [six]) (by decide) (by decide))) fun _ a hand => ?_
  have en := (reached_at e first calls hand).entered
  have ha : Here s arr ctx 90000 a := (hn.less (k' := 1320 + 90000) (by decide)).on
    (handover_call hn.blocks hn.accounts (Nat.le_trans (by decide) hn.left) hand).1.frame
  have s1 := en.stack; have s2 := en.below; have s3 := en.above
  have v40 : (values + Val.buffer).toNat = values.toNat + 40 := plus (by show values.toNat + 40 < _; omega)
  have v48 : (values + Val.vault).toNat = values.toNat + 48 := plus (by show values.toNat + 48 < _; omega)
  have kept {x y : SvmState} {p k : Nat} (h : Here s arr ctx 90000 x) (w : Wrote p k x y) (q : p + k ≤ ctx.toNat := by omega) :
      Here s arr ctx 90000 y := by
    have r (j : UInt64) (l : j.toNat < 30) : y.readU64 (arr + 8 * j) = x.readU64 (arr + 8 * j) := by
      have at_ := slot h.accounts.input j l
      have e1 : (8 * j).toNat = 8 * j.toNat := by rw [UInt64.toNat_mul]; simp; omega
      have e2 : (arr + 8 * j).toNat = arr.toNat + 8 * j.toNat := by rw [plus (by omega), e1]
      exact w.r64 (.inr (by omega)) (by omega)
    have b := h.blocks
    have hl := b.low; have hh := b.high
    refine ⟨⟨by rw [w.sp]; exact b.top, by rw [w.sp]; exact b.low, b.high, ?_⟩, ⟨⟨by rw [w.sp]; exact h.accounts.input.low, ahigh,
      fun i l => by rw [r i l]; exact h.accounts.input.acc i l,
      fun i j l m => by rw [r i l, r j m]; exact h.accounts.input.apart i j l m⟩,
      fun i j l m q => h.accounts.distinct i j l m (by rwa [r i l, r j m] at q)⟩, fun i l => (r i l).trans (h.same i l), by rw [w.sp]; exact h.left⟩
    have e0 : ctx + Ctx.list = ctx := UInt64.add_zero ctx
    have l := b.list
    rw [e0] at l ⊢
    exact (w.r64 (.inr q) (by omega)).trans l
  have put {p o v' : UInt64} {x y : SvmState} {i : Unit} (h : Here s arr ctx 90000 x) (q : (p + o).toNat + 8 ≤ ctx.toNat)
      (st : storeU64 p o v' x = .ok i y) : Here s arr ctx 90000 y := kept h (stored64 st (by omega)) q
  unfold afterHandover
  refine only_bind still fun _ _ l1 => ?_
  obtain rfl := (GraduationProofs.received_checked l1).2.2.symm
  refine only_bind still fun _ a2 l1 => ?_
  have ha := kept ha (GraduationProofs.capacity_writes l1 (by omega))
  refine only_bind still fun _ _ l1 => only_bind still fun _ _ l2 => only_bind still fun _ b w1 => ?_
  obtain rfl := (reads l1).symm
  obtain rfl := (reads l2).symm
  have hb := put ha (by omega) w1
  refine only_bind still fun _ _ l1 => only_bind still fun _ _ l2 => only_bind still fun _ w w2 => ?_
  obtain rfl := (reads l1).symm
  obtain rfl := (reads l2).symm
  have hw := put hb (by omega) w2
  refine only_bind still fun _ _ l1 => only_bind still fun _ _ l2 => only_bind still fun _ _ l3 => ?_
  obtain ⟨e1, q⟩ := GraduationProofs.acc_ok.mp l1
  obtain rfl := q.symm
  obtain ⟨e2, q⟩ := GraduationProofs.acc_ok.mp l2
  obtain rfl := q.symm
  obtain rfl := (reads l3).symm
  refine only_bind (callDeposit_targets (hw.less (by decide))) fun _ d1 c1 => ?_
  have h1 : Here s arr ctx 80000 d1 := (hw.less (k' := 744 + 80000) (by decide)).on
    (deposit_guard (j := 12) (k := 19) hw.blocks hw.accounts (Nat.le_trans (by decide) hw.left) (by decide) (by decide) e1 e2 c1).frame
  refine only_bind (init_portfolio_sends (h1.sends (by simp [six]) (by decide) (by decide))) fun _ d2 c2 => ?_
  have h2 : Here s arr ctx 70000 d2 := (h1.less (k' := 744 + 70000) (by decide)).on
    (init_portfolio_guard h1.blocks h1.accounts (Nat.le_trans (by decide) h1.left) c2).frame
  refine only_bind still fun _ _ l1 => only_bind still fun _ _ l2 => only_bind still fun _ _ l3 => ?_
  obtain ⟨e1, q⟩ := GraduationProofs.acc_ok.mp l1
  obtain rfl := q.symm
  obtain ⟨e2, q⟩ := GraduationProofs.acc_ok.mp l2
  obtain rfl := q.symm
  obtain rfl := (reads l3).symm
  refine only_bind (callDeposit_targets (h2.less (by decide))) fun _ d3 c3 => ?_
  have h3 : Here s arr ctx 60000 d3 := (h2.less (k' := 744 + 60000) (by decide)).on
    (deposit_guard (j := 15) (k := 8) h2.blocks h2.accounts (Nat.le_trans (by decide) h2.left) (by decide) (by decide) e1 e2 c3).frame
  refine only_bind (init_matcher_sends (h3.sends (by simp [six]) (by decide) (by decide))) fun _ d4 c4 => ?_
  have h4 : Here s arr ctx 50000 d4 := (h3.less (k' := 640 + 50000) (by decide)).on
    (init_matcher_guard h3.blocks h3.accounts (Nat.le_trans (by decide) h3.left) c4).frame
  refine only_bind (bind_matcher_sends (h4.sends (by simp [six]) (by decide) (by decide))) fun _ z c5 => ?_
  have h5 : Here s arr ctx 40000 z := (h4.less (k' := 448 + 40000) (by decide)).on
    (bind_guard h4.blocks h4.accounts (Nat.le_trans (by decide) h4.left) c5).frame
  refine only_bind still fun _ _ l1 => ?_
  obtain rfl := (GraduationProofs.deposited l1).2.symm
  exact only_bind (close_receiver_sends (h5.sends (by simp [six]) (by decide) (by decide))) fun _ _ _ => still

/-! ### The reservation -/

/-- **`ReserveMarket` calls only Core and the System program.** -/
theorem reserve_targets (a : Ten s arr) (deep : 21000 ≤ s.stackSp.toNat) :
    Only (To s arr [8, 9]) (reserveMarket arr data program) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  rw [reserve_split]
  refine only_bind still fun r m first => ?_
  obtain ⟨am, rm, f⟩ := ten_of_entry a deep first
  obtain ⟨keys, c, ceiling, fee⟩ := r
  dsimp only
  have names (i : UInt64) (li : i.toNat < 10) : role m arr i = role s arr i := a.same f li
  have create : Only (To s arr [8, 9]) (createReserved arr data keys) m := by
    unfold createReserved fundAddress
    refine only_bind still fun _ _ l1 => only_bind still fun _ _ l2 => ?_
    obtain rfl := (reads l1).symm
    obtain ⟨e, q⟩ := GraduationProofs.acc_ok.mp l2
    obtain rfl := q.symm
    obtain rfl := e.trans (names 9 (by decide))
    have to : ∀ (m : UInt64 → UInt8) (i : CpiInvocation), i.progKeyPtr = role s arr 9 + 8 → To s arr [8, 9] m i :=
      fun _ _ key => ⟨9, by simp, key⟩
    iterate 9 refine only_bind still fun _ _ _ => ?_
    refine only_bind (only_bind still fun held _ _ => ?_) fun _ _ _ => only_bind (allocate_sends fun m i _ key _ => to m i key) fun _ _ _ =>
      only_bind still fun _ _ _ => assign_sends fun m i _ key _ => to m i key
    split
    · exact system_transfer_sends fun m i _ key _ => to m i key
    · exact still
  refine only_bind create fun _ n made => ?_
  have fn := create_frame am made
  have rn := fn.room
  exact create_market_sends fun w _ _ hu _ key _ => ⟨8, by simp, by
    have x := am.input.low; have x' := am.input.high; have x'' := fn.low
    have e : (arr + 8 * 8).toNat = arr.toNat + 64 := plus (n := 64) (by simp; omega)
    have word : memReadU64 w (arr + 8 * 8) = role n arr 8 :=
      read64_same (s := n) (t := { n with mem := w }) (by omega) fun x l _ => hu (by omega) x (by omega)
    rw [key, word, show role n arr 8 = role m arr 8 from am.same fn (by decide), names 8 (by decide)]⟩

end

end
end PerpUpG0004.LpTargets
