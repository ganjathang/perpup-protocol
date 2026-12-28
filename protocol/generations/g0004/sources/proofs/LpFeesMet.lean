/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The instructions that settle fees on their way meet the premises of the statements about `settleFees` (LpFeesSettled.lean) when
  they call it: `SettleFees`, `SettleLocked`, `ExecuteLpRequest`, `RedeemResolved` and `RecoverOrphan`. Each is written here once
  more with a hole in the place of `settleFees`. That the hole is where the program has `settleFees` is `rfl`. The statement for
  each: an accepted run stays the same accepted run if the hole is filled with any function that agrees with `settleFees` where the
  premises hold. So the run calls `settleFees` nowhere else.
-/
import PerpUpG0004.LpAsked

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.LpFeesMet

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpCollected (role)
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Spaced Lengths Housed housed_slots Slots)
open PerpUpG0004.LpFeeCalls (acct used used_small Block)
open PerpUpG0004.LpFeesSettled (statusOf)
open PerpUpG0004.LpCohortStages (Opened)
open PerpUpG0004.LpTerminal (behind keys_behind)
open PerpUpG0004.LpSteps (acc_ok)
open PerpUpG0004.LpPassing (past_acc past_load past_require)

/-- A function in the place of `settleFees`: the block of accounts and the pool's record. -/
abbrev Hole := UInt64 → UInt64 → SolanaM Unit

/-- What the statements about `settleFees` ask of an accepted run from `u` to `t`: the record is that of the block's pool, and the
    market is gone (`settle_gone`) or the run is `LpFeesSettled.Accepted`. -/
def Met (room : UInt64 → Nat) (block p : UInt64) (u t : SvmState) : Prop :=
  p = acct u block Blk.pool + 88 ∧
    (statusOf (acct u block Blk.market) p u = marketGone ∨ LpFeesSettled.Accepted room u t block)

/-- `fees` does what `settleFees` does wherever the premises hold. Elsewhere it may do anything, also fail. -/
def Agrees (room : UInt64 → Nat) (fees : Hole) : Prop :=
  ∀ block p u t, Met room block p u t → settleFees block p u = .ok () t → fees block p u = .ok () t

section
variable {α β : Type} {room : UInt64 → Nat} {fees : Hole} {s u t : SvmState} {b : β}

/-- One step of a run, and another way to go on behind it. -/
theorem under {m : SolanaM α} {f g : α → SolanaM β} (run : (m >>= f) s = .ok b t)
    (h : ∀ a v, m s = .ok a v → f a v = .ok b t → g a v = .ok b t) : (m >>= g) s = .ok b t := by
  obtain ⟨a, v, e, r⟩ := bind_ok.mp run
  exact bind_ok.mpr ⟨a, v, e, h a v e r⟩

/-- The same with another first step. -/
theorem instead {m m' : SolanaM α} {f : α → SolanaM β} (run : (m >>= f) s = .ok b t)
    (h : ∀ a v, m s = .ok a v → m' s = .ok a v) : (m' >>= f) s = .ok b t := by
  obtain ⟨a, v, e, r⟩ := bind_ok.mp run
  exact bind_ok.mpr ⟨a, v, h a v e, r⟩

/-- The hole, filled where the premises hold. -/
theorem fill {block p : UInt64} {f : Unit → SolanaM β} (h : Agrees room fees) (run : (settleFees block p >>= f) u = .ok b t)
    (met : ∀ v, settleFees block p u = .ok () v → Met room block p u v) : (fees block p >>= f) u = .ok b t := by
  obtain ⟨a, v, e, r⟩ := bind_ok.mp run
  exact bind_ok.mpr ⟨a, v, h _ _ _ _ (met v e) e, r⟩

theorem fill_last {block p : UInt64} (h : Agrees room fees) (run : settleFees block p u = .ok () t)
    (met : ∀ v, settleFees block p u = .ok () v → Met room block p u v) : fees block p u = .ok () t := h _ _ _ _ (met t run) run
end

section
variable {k : Nat} {room : UInt64 → Nat} {K : UInt64 → Prop} {s z r t : SvmState} {block arr : UInt64} {n : Nat}

/-- The premises, from a state `r` in which the accounts of the block are `Housed`. -/
theorem met_housed (b : Block r block) (stack : 3104 ≤ r.stackSp.toNat) (housed : Housed room K r)
    (mine : ∀ i ∈ used, K (acct r block i)) (kp : KeyApart r block Blk.pool [Blk.market, Blk.portfolio, Blk.feeEscrow, Blk.vault])
    (km : KeyApart r block Blk.market [Blk.portfolio, Blk.feeEscrow, Blk.vault])
    (kf : KeyApart r block Blk.portfolio [Blk.market, Blk.feeEscrow, Blk.vault])
    (run : settleFees block (acct r block Blk.pool + 88) r = .ok () t) : Met room block (acct r block Blk.pool + 88) r t := by
  refine ⟨rfl, (Classical.em _).imp id fun here => ⟨b, stack, here, run, fun i m => housed.sized _ (mine i m), ?_, kp, km, kf⟩⟩
  exact fun i m j l => housed.beside _ _ (mine i m) (mine j l)

/-- The premises behind the claim or the refresh, for an instruction that has written only stack before. -/
theorem met_opened (i : Input s block 13) (us : Uses k s z) (hs : settingOf z = settingOf s) (o : Opened block z r)
    (stack : k + 3504 ≤ s.stackSp.toNat) (housed : Housed room K s) (mine : ∀ j : UInt64, j.toNat < 13 → K (role s block j))
    (kp : KeyApart s block 0 [2, 3, 6, 8]) (km : KeyApart s block 2 [3, 6, 8]) (kf : KeyApart s block 3 [2, 6, 8])
    (run : settleFees block (role s block 0 + 88) r = .ok () t) : Met room block (role s block 0 + 88) r t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have q := us.room; have q' := o.ran.room
  have ez (j : UInt64) (l : j.toNat < 13) : acct z block j = role s block j := i.same us.ran j l
  have hz := housed.uses us hs (by omega)
  have mz (j : UInt64) (m : j ∈ used) : K (acct z block j) := by rw [ez j (used_small j m)]; exact mine j (used_small j m)
  have l := o.lets room K hz mz
  have all := us.ran.trans o.ran
  have er (j : UInt64) (l : j.toNat < 13) : acct r block j = role s block j := i.same all j l
  have name (j : UInt64) (lj : j.toNat < 13) : readPubkey r (role s block j + 8) = readPubkey s (role s block j + 8) :=
    (l.names _ (mine j lj)).trans (us.name (near (i.acc j lj) (by omega)).1 (by decide))
  have move {x : UInt64} {js : List UInt64} (lx : x.toNat < 13) (lj : js.all (fun j => decide (j.toNat < 13)) = true)
      (h : KeyApart s block x js) : KeyApart r block x js := fun j m => by
    have lj := LpTerminal.small lj j m
    rw [show r.readU64 (block + 8 * x) = _ from er x lx, show r.readU64 (block + 8 * j) = _ from er j lj, name x lx, name j lj]
    exact h j m
  have e0 : acct r block Blk.pool = role s block 0 := er 0 (by decide)
  rw [← e0] at run ⊢
  exact met_housed (LpTerminal.block_of (i.keep all)) (by omega) l.housed
    (fun j m => by rw [er j (used_small j m)]; exact mine j (used_small j m)) (move (by decide) (by decide) kp)
    (move (by decide) (by decide) km) (move (by decide) (by decide) kf) run

/-- The same for an instruction whose block begins at its account 1. -/
theorem met_behind (i : Input s arr n) (more : 14 ≤ n) (spaced : Spaced room s arr n) (lens : Lengths room s arr n)
    (us : Uses k s z) (hs : settingOf z = settingOf s) (o : Opened (arr + 8) z r) (stack : k + 3504 ≤ s.stackSp.toNat)
    (kp : KeyApart s arr 1 [3, 4, 7, 9]) (km : KeyApart s arr 3 [4, 7, 9]) (kf : KeyApart s arr 4 [3, 7, 9])
    (run : settleFees (arr + 8) (role s arr 1 + 88) r = .ok () t) : Met room (arr + 8) (role s arr 1 + 88) r t := by
  obtain ⟨ib, eb⟩ := behind i more
  obtain ⟨kp', km', kf'⟩ := keys_behind i more kp km kf
  have e0 : role s (arr + 8) 0 = role s arr 1 := eb 0 (by decide)
  rw [← e0] at run ⊢
  exact met_opened ib us hs o stack (housed_slots i spaced lens) (fun j l => by
    rw [eb j l]; exact ⟨j + 1, by rw [plus (n := 1) (by simp; omega)]; simp; omega, rfl⟩) kp' km' kf' run

/-- The claim before a settlement of a market that has wound down. -/
theorem claim_opened {status : UInt64} (b : Block z block) (stack : 272 ≤ z.stackSp.toNat)
    (known : knownMarket (acct z block Blk.market) (acct z block Blk.pool + 88) z = .ok status z) (late : status ≥ 2)
    (claim : claimPool block z = .ok () r) : Opened block z r := by
  have read : marketStatus (acct z block Blk.market) (acct z block Blk.pool + 88) z = .ok status z := by
    unfold knownMarket at known
    obtain ⟨x, _, h, k⟩ := bind_ok.mp known
    obtain rfl := (reads h).symm
    obtain ⟨_, _, -, k⟩ := bind_ok.mp k
    obtain ⟨rfl, -⟩ := pure_ok.mp k
    exact h
  obtain ⟨_, op⟩ := LpCohortStages.claimPool_runs b stack read fun q => by rw [q] at late; exact absurd late (by decide)
  exact op.2 _ _ claim
end

/-! ### The instructions with a hole -/

def settleFeesAloneWith (fees : Hole) (arr program : UInt64) : SolanaM Unit := do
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
  fees block p

def prepareSettlementWith (fees : Hole) (block p : UInt64) : SolanaM Unit := do
  let market ← acc block Blk.market
  let status ← knownMarket market p
  if status >= 2 then
    claimPool block
    fees block p
    SolanaM.require (← marketSwept market p) errNotSwept
  else
    let clock ← stackAlloc 40
    SolanaM.require (status == 0) errWindDown
    readClock clock
    let m := AccountView.dataPtr market
    let code := settleCode status (← loadU64 clock 0) (← loadU64 m Mkt.lastOracleSlot) (← loadU64 m Mkt.maxStaleness)
    SolanaM.require (code == 0) code
    checkValuation block clock 0 false
    refreshPool block 0
    fees block p

def settleLockedWith (fees : Hole) (arr data program : UInt64) : SolanaM Unit := do
  let block := arr + 8
  let p ← checkSettleAccounts arr program
  let bump ← checkEpochEnd arr p program
  SolanaM.require ((← loadU64 p Pool.lockedShares) != 0) errNothingLocked
  prepareSettlementWith fees block p
  let v ← stackAlloc PoolVal.block
  readValues block v
  let pay ← cohortPayment v
  raise (p + Pool.settledUnpaid) pay
  let epoch ← loadU64 p Pool.lockEpoch
  SolanaM.require (epoch != 0xffffffffffffffff) errOverflow
  let fund ← loadU64 data 1
  requireFunded (← acc arr 15) fund
  writeEpochEnd arr program bump fund pay
  withdraw block v (← acc arr 14) pay
  storeU64 p Pool.lockedShares 0
  storeU64 p Pool.lockEpoch (epoch + 1)

def executePricedWith (fees : Hole) (arr way r clock : UInt64) : SolanaM Unit := do
  let block := arr + 8
  let v ← stackAlloc PoolVal.block
  let e ← dataAt arr 5
  let kind ← loadU8 r Req.kind
  SolanaM.require (priceQualifies (← loadU64 e Price.postedSlot) (← loadU64 e Price.publishTime) (← loadU64 r Req.requestSlot) (← loadU64 r Req.requestTime)) errNoRound
  checkValuation block clock 0 true
  if kind == 0 then SolanaM.require (!(← overdue (← acc arr 3) (← loadU64 clock 0))) errDepositStale
  refreshPool block 0
  fees block (← dataAt arr 1)
  readValues block v
  if kind == 0 then executeDeposit arr way r v else executeRedemption arr way r v

/-- The checks and the choice between a price and the return are in one definition, `LpRequestSteps.opened`. -/
def executeLpRequestWith (fees : Hole) (arr program count : UInt64) : SolanaM Unit := do
  let x ← LpRequestSteps.opened arr program count
  if x.2.2.2 then executePricedWith fees arr x.1 x.2.1 x.2.2.1 else returnAsset arr x.1 x.2.1

def redeemResolvedWith (fees : Hole) (arr data program : UInt64) : SolanaM Unit := do
  let block := arr + 8
  let p ← checkRedeemer arr data program
  claimPool block
  fees block p
  SolanaM.require (← marketSwept (← acc arr 3) p) errNotSwept
  let v ← stackAlloc PoolVal.block
  readValues block v
  let pay ← terminalPayment data v
  let holder ← acc arr 0
  let dest ← acc arr 15
  let mint ← acc arr 2
  SolanaM.require (← usable dest (← acc arr 10) (AccountView.keyPtr holder)) errDestination
  let shares ← loadU64 data 1
  tokenBurn (← acc arr 11) (← acc arr 14) mint holder shares
  SolanaM.require ((← loadU64 v PoolVal.ordinary) - (← supply mint) == shares) errAccounting
  withdraw block v dest pay

def recoverOrphanWith (fees : Hole) (block program : UInt64) : SolanaM Unit := do
  let v ← stackAlloc PoolVal.block
  blockWritable block
  let p ← lpPool (← acc block Blk.pool) program
  blockBindings block p program
  requireOwnerless block p
  SolanaM.require ((← knownMarket (← acc block Blk.market) p) >= 2) errOrphanOpen
  claimPool block
  fees block p
  readValues block v
  let amount ← loadU64 v PoolVal.available
  SolanaM.require (amount != 0) errOrphan
  creditTreasury p amount
  withdraw block v (← acc block Blk.feeEscrow) amount
  storeU64 p Pool.ownerlessAccrued ((← loadU64 p Pool.ownerlessAccrued) + amount)

/-- **The holes are where the programs call `settleFees`.** -/
theorem holes : settleFeesAlone = settleFeesAloneWith settleFees ∧ prepareSettlement = prepareSettlementWith settleFees ∧
    settleLocked = settleLockedWith settleFees ∧ executePriced = executePricedWith settleFees ∧
    redeemResolved = redeemResolvedWith settleFees ∧ recoverOrphan = recoverOrphanWith settleFees :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem request_hole : executeLpRequest = executeLpRequestWith settleFees := by
  funext arr program count
  rw [LpRequestSteps.request_split]
  rfl

/-! ### What each instruction meets -/

section
variable {room : UInt64 → Nat} {fees : Hole} {s t : SvmState} {arr data program count : UInt64}

/-- **`RedeemResolved`** calls `settleFees` where its premises hold. -/
theorem terminal_meets (a : Agrees room fees) (i : Input s arr 16) (stack : 8192 ≤ s.stackSp.toNat)
    (spaced : Spaced room s arr 16) (lens : Lengths room s arr 16) (kp : KeyApart s arr 1 [3, 4, 7, 9])
    (km : KeyApart s arr 3 [4, 7, 9]) (kf : KeyApart s arr 4 [3, 7, 9]) (run : redeemResolved arr data program s = .ok () t) :
    redeemResolvedWith fees arr data program s = .ok () t := by
  rw [holes.2.2.2.2.1] at run
  refine under run fun p z ck go => under go fun _ r cl go => fill a go fun v sf => ?_
  obtain ⟨rfl, us, hs, -, -, -, status, known, late⟩ := LpTerminal.redeemer_ok i ck (by omega)
  have q := us.room
  have b := LpTerminal.block_of ((behind i (by decide)).1.keep us.ran)
  have e (j : UInt64) (l : j.toNat < 13) : acct z (arr + 8) j = role s arr (j + 1) :=
    ((behind i (by decide)).1.same us.ran j l).trans ((behind i (by decide)).2 j l)
  exact met_behind i (by decide) spaced lens us hs (claim_opened b (by omega) (by rw [e _ (by decide), e _ (by decide)]; exact known)
    late cl) (by omega) kp km kf sf

/-- **`RecoverOrphan`** calls `settleFees` where its premises hold. -/
theorem orphan_meets (a : Agrees room fees) (i : Input s arr 13) (stack : 8192 ≤ s.stackSp.toNat)
    (spaced : Spaced room s arr 13) (lens : Lengths room s arr 13) (kp : KeyApart s arr 0 [2, 3, 6, 8])
    (km : KeyApart s arr 2 [3, 6, 8]) (kf : KeyApart s arr 3 [2, 6, 8]) (run : recoverOrphan arr program s = .ok () t) :
    recoverOrphanWith fees arr program s = .ok () t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  rw [holes.2.2.2.2.2] at run
  refine under run fun v s0 al go => under go fun _ s1 bw go => under go fun _ s2 a0 go => under go fun p z1 pl go =>
    under go fun _ z2 bb go => under go fun _ z3 ro go => under go fun _ z4 a2 go => under go fun status z5 kn go =>
    under go fun _ z6 rq go => under go fun _ r cl go => fill a go fun v sf => ?_
  obtain ⟨ev, sv, us⟩ := alloc_ok al (by decide) (by change 72 ≤ _; omega)
  have n72 : PoolVal.block.toNat = 72 := rfl
  obtain rfl := (LpCohortCalls.block_writable bw).symm
  obtain ⟨rfl, e⟩ := acc_ok.mp a0
  obtain rfl := e.symm
  rw [i.same us.ran Blk.pool (by decide)] at pl
  have q0 := us.room; have q0' := us.low
  obtain ⟨rfl, u1, -⟩ := LpSteps.pool_ok pl (by omega)
  have q1 := u1.room; have q1' := u1.low
  have ua := us.trans u1
  have u2 := (LpCohortCalls.bindings_ok bb (LpTerminal.block_of (i.keep ua.ran)) (by omega)).1
  have ub := ua.trans u2
  have q2 := u2.room; have q2' := u2.low
  obtain rfl := (reads ro).symm
  obtain ⟨rfl, e⟩ := acc_ok.mp a2
  obtain rfl := e.symm
  obtain rfl := (reads kn).symm
  obtain ⟨late, e⟩ := require_ok.mp rq
  obtain rfl := e.symm
  have e0 : acct z2 arr Blk.pool = role s arr 0 := i.same ub.ran 0 (by decide)
  exact met_opened i ub ((setting_ok bb).trans ((setting_ok pl).trans (setting_ok al)))
    (claim_opened (LpTerminal.block_of (i.keep ub.ran)) (by omega) (by rw [e0]; exact kn) (of_decide_eq_true late) cl)
    (by omega) (housed_slots i spaced lens) (fun j l => ⟨j, l, rfl⟩) kp km kf sf

/-- One account written into the block, and another way to go on behind it. -/
theorem put_under {β : Type} {z : SvmState} {b o i : UInt64} {x : β} {m : List (UInt64 × UInt64)} {f g : Unit → SolanaM β}
    (h : LpPassing.Filling s arr b z m) (inp : Input s arr 10) (e : b.toNat + 104 = s.stackSp.toNat) (l : i.toNat < 10)
    (d : o.toNat + 8 ≤ 104 ∧ ∀ e ∈ m, e.1.toNat + 8 ≤ 104 ∧ (e.1.toNat + 8 ≤ o.toNat ∨ o.toNat + 8 ≤ e.1.toNat))
    (run : (acc arr i >>= fun a => storeU64 b o a >>= f) z = .ok x t)
    (k : ∀ y, LpPassing.Filling s arr b y ((o, i) :: m) → f () y = .ok x t → g () y = .ok x t) :
    (acc arr i >>= fun a => storeU64 b o a >>= g) z = .ok x t := by
  refine under run fun a v ac go => under go fun _ y st go => k y ?_ go
  obtain ⟨y', fy, e'⟩ := h.add inp e l d (f := fun _ => pure ()) (bind_ok.mpr ⟨a, v, ac, bind_ok.mpr ⟨(), y, st, rfl⟩⟩)
  obtain ⟨-, rfl⟩ := pure_ok.mp e'
  exact fy

theorem writable_under {β : Type} {z : SvmState} {i : UInt64} {x : β} {f g : Unit → SolanaM β}
    (run : (acc arr i >>= fun a => Wrapper.requireWritable a >>= f) z = .ok x t) (k : f () z = .ok x t → g () z = .ok x t) :
    (acc arr i >>= fun a => Wrapper.requireWritable a >>= g) z = .ok x t := by
  refine under run fun a v ac go => under go fun _ y w last => ?_
  obtain ⟨-, rfl⟩ := acc_ok.mp ac
  obtain rfl := LpSteps.writes_ok w
  exact k last

/-- **`SettleFees`** calls `settleFees` where its premises hold. -/
theorem fees_meets (a : Agrees room fees) (i : Input s arr 10) (own : Near s program) (stack : 4096 ≤ s.stackSp.toNat)
    (spaced : Spaced room s arr 10) (lens : Lengths room s arr 10) (kp : KeyApart s arr 0 [1, 2, 4, 6])
    (km : KeyApart s arr 1 [2, 4, 6]) (kf : KeyApart s arr 2 [1, 4, 6]) (run : settleFeesAlone arr program s = .ok () t) :
    settleFeesAloneWith fees arr program s = .ok () t := by
  have size : Blk.size.toNat = 104 := rfl
  rw [holes.1] at run
  refine under run fun b s0 al go => ?_
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) (by omega)
  rw [size] at e us
  have f0 : LpPassing.Filling s arr b s0 [] := ⟨us, sp, setting_ok al, fun _ m => absurd m List.not_mem_nil⟩
  refine put_under f0 i e (by decide) (by decide) go fun _ f1 go => put_under f1 i e (by decide) (by decide) go fun _ f2 go =>
    put_under f2 i e (by decide) (by decide) go fun _ f3 go => put_under f3 i e (by decide) (by decide) go fun _ f4 go =>
    put_under f4 i e (by decide) (by decide) go fun _ f5 go => put_under f5 i e (by decide) (by decide) go fun _ f6 go =>
    put_under f6 i e (by decide) (by decide) go fun _ f7 go => put_under f7 i e (by decide) (by decide) go fun _ f8 go =>
    put_under f8 i e (by decide) (by decide) go fun _ f9 go => put_under f9 i e (by decide) (by decide) go fun z f10 go => ?_
  refine writable_under go fun go => writable_under go fun go => writable_under go fun go => writable_under go fun go =>
    writable_under go fun go => under go fun p _ ac go => under go fun p z1 pl go => under go fun _ z2 mb go =>
    under go fun _ z3 pb go => fill_last a go fun v sf => ?_
  obtain ⟨rfl, q⟩ := acc_ok.mp ac
  obtain rfl := q.symm
  rw [i.same f10.1.ran 0 (by decide)] at pl
  obtain rfl := LpPassing.market_same mb
  obtain ⟨rfl, r⟩ := LpPassing.fees_ready i own stack spaced lens kp km kf e f10 pl pb
  have q := r.goes.ran.room
  rw [← r.at0] at sf ⊢
  exact met_housed r.block (by omega) r.goes.lets.housed r.all r.poolKey r.marketKey r.portfolioKey sf

/-- The preparation of a settlement, for premises that hold behind its claim or its refresh. -/
theorem prepare_meets {block p : UInt64} (a : Agrees room fees) (b : Block s block) (stack : 3600 ≤ s.stackSp.toNat)
    (hp : p = acct s block Blk.pool + 88)
    (met : ∀ z r v, Uses 40 s z → settingOf z = settingOf s → Opened block z r → settleFees block p r = .ok () v →
      Met room block p r v)
    (run : prepareSettlement block p s = .ok () t) : prepareSettlementWith fees block p s = .ok () t := by
  rw [holes.2.1] at run
  refine under run fun m _ ac go => under go fun status _ kn go => ?_
  obtain ⟨rfl, q⟩ := acc_ok.mp ac
  obtain rfl := q.symm
  obtain rfl := (reads kn).symm
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := b.low; have h2 := b.high
  by_cases late : status ≥ 2
  · rw [ite_eq_left late] at go ⊢
    refine under go fun _ r cl go => fill a go fun v sf => ?_
    exact met _ _ v ((Uses.refl s).more (by decide)) rfl (claim_opened b (by omega) (by rw [← hp]; exact kn) late cl) sf
  · rw [ite_eq_right late] at go ⊢
    refine under go fun clock s0 al go => under go fun _ _ rq go => under go fun _ s1 ck go => under go fun _ _ l1 go =>
      under go fun _ _ l2 go => under go fun _ _ l3 go => under go fun _ _ fine go => under go fun _ _ cv go =>
      under go fun _ r rf go => fill_last a go fun v sf => ?_
    obtain rfl := (require_ok.mp rq).2.symm
    obtain rfl := (load64_ok.mp l1).2.symm
    obtain rfl := (load64_ok.mp l2).2.symm
    obtain rfl := (load64_ok.mp l3).2.symm
    obtain rfl := (require_ok.mp fine).2.symm
    obtain rfl := (reads cv).symm
    obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) (by simp; omega)
    have n : (40 : UInt64).toNat = 40 := rfl
    have w : Wrote clock.toNat 40 s0 s1 := by
      steps [readClock] at ck
      obtain ⟨_, _, ck, -, -, rfl⟩ := ck
      exact clock_wrote ck (by omega)
    have us1 : Uses 40 s s1 := us.wrote w (by omega)
    have q := us1.room
    obtain ⟨_, op⟩ := LpCohortStages.refreshPool_runs (b.keep us1.ran) (by omega)
    exact met _ _ v us1 ((setting_ok ck).trans (setting_ok al)) (op.2 _ _ rf) sf

/-- **`SettleLocked`** calls `settleFees` where its premises hold. -/
theorem cohort_meets (a : Agrees room fees) (h : LpCohortSettled.Accepted room s t arr data program) :
    settleLockedWith fees arr data program s = .ok () t := by
  have i := h.input
  have stack := h.stack
  have run := h.run
  rw [holes.2.2.1] at run
  refine under run fun p s1 c1 go => under go fun bump s2 c2 go => under go fun _ _ l1 go => under go fun _ _ some' go =>
    instead go fun _ v pr => ?_
  obtain ⟨rfl, us1, -⟩ := LpCohortCalls.settler_ok c1 i (by omega)
  obtain ⟨us2, -, -⟩ := LpCohortCalls.epoch_free c2 (i.keep us1.ran) (by decide) (by have := us1.room; omega)
  obtain rfl := (load64_ok.mp l1).2.symm
  obtain rfl := (require_ok.mp some').2.symm
  have us : Uses 600 s s2 := us1.trans us2
  have hs : settingOf s2 = settingOf s := (setting_ok c2).trans (setting_ok c1)
  have q := us.room
  obtain ⟨ib, eb⟩ := behind i (by decide)
  have b := LpTerminal.block_of (ib.keep us.ran)
  have lay := h.layout
  have some (j : UInt64) (m : j ∈ [(3 : UInt64), 4, 7, 9]) : j ∈ [(0 : UInt64), 3, 4, 7, 9, 14, 15] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢
    rcases m with rfl | rfl | rfl | rfl <;> decide
  refine prepare_meets a b (by omega) ?_ (fun z r v uz hz o sf => ?_) (holes.2.1 ▸ pr)
  · rw [show acct s2 (arr + 8) Blk.pool = role s (arr + 8) 0 from ib.same us.ran 0 (by decide), eb 0 (by decide)]; rfl
  · refine met_behind i (by decide) h.layout.spaced h.lens (us.trans uz) (hz.trans hs) o (by omega)
      (fun j m => lay.pool j (some j m)) lay.market (fun j m => lay.portfolio j ?_) sf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢
    rcases m with rfl | rfl | rfl <;> simp

/-- **`ExecuteLpRequest`** calls `settleFees` where its premises hold, for a deposit and for a redemption. A priced run
    calls it before it decides, also if it then returns the asset; only the return without a price does not. -/
theorem request_meets (a : Agrees room fees) (i : Input s arr 21) (own : Near s program) (stack : 8192 ≤ s.stackSp.toNat)
    (spaced : Spaced room s arr 21) (lens : Lengths room s arr 21) (kp : KeyApart s arr 1 [3, 4, 7, 9])
    (km : KeyApart s arr 3 [4, 7, 9]) (kf : KeyApart s arr 4 [3, 7, 9]) (run : executeLpRequest arr program count s = .ok () t) :
    executeLpRequestWith fees arr program count s = .ok () t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  rw [request_hole] at run
  refine under run fun ⟨way, r, clock, priced⟩ e op go => ?_
  obtain ⟨rfl, u, -, -⟩ := LpRequestSteps.opened_ok op i (by omega) own
  have q := u.room; have q' := u.low
  cases priced with
  | false => exact go
  | true =>
    dsimp only at go ⊢
    rw [ite_eq_left rfl] at go ⊢
    /- What stands behind the checks of the price, in both kinds of a request. -/
    have hole {f : Unit → SolanaM Unit} {z : SvmState} (al : Uses 72 e z) (hz : settingOf z = settingOf e)
        (go : (refreshPool (arr + 8) 0 >>= fun _ => dataAt arr 1 >>= fun p => settleFees (arr + 8) p >>= f) z = .ok () t) :
        (refreshPool (arr + 8) 0 >>= fun _ => dataAt arr 1 >>= fun p => fees (arr + 8) p >>= f) z = .ok () t := by
      have q2 := al.room
      have all := u.trans al
      refine under go fun _ x rf go => under go fun p _ da go => fill a go fun v sf => ?_
      obtain ⟨_, op'⟩ := LpCohortStages.refreshPool_runs (LpTerminal.block_of ((behind i (by decide)).1.keep all.ran)) (by omega)
      have o := op'.2 _ _ rf
      obtain ⟨rfl, q3⟩ := LpRuns.dataAt_ok da
      obtain rfl := q3.symm
      rw [show x.readU64 (arr + 8 * 1) = role s arr 1 from i.same (all.ran.trans o.ran) 1 (by decide)] at sf ⊢
      exact met_behind i (by decide) spaced lens all (hz.trans (setting_ok op)) o (by omega) kp km kf sf
    refine under go fun v z al go => under go fun _ _ d go => under go fun kind _ l1 go => under go fun _ _ l2 go =>
      under go fun _ _ l3 go => under go fun _ _ l4 go => under go fun _ _ l5 go => under go fun _ _ rq go =>
      under go fun _ _ cv go => ?_
    obtain ⟨-, -, us⟩ := alloc_ok al (by decide) (by change 72 ≤ _; omega)
    have hz := setting_ok al
    obtain rfl := (LpRuns.dataAt_ok d).2.symm
    obtain rfl := (reads l1).symm
    obtain rfl := (load64_ok.mp l2).2.symm
    obtain rfl := (load64_ok.mp l3).2.symm
    obtain rfl := (load64_ok.mp l4).2.symm
    obtain rfl := (load64_ok.mp l5).2.symm
    obtain rfl := (require_ok.mp rq).2.symm
    obtain rfl := (reads cv).symm
    by_cases k : (kind == 0) = true
    · rw [ite_eq_left k] at go ⊢
      refine under go fun _ _ ac go => under go fun _ _ l6 go => under go fun _ _ od go => under go fun _ _ rq' go => ?_
      obtain rfl := (acc_ok.mp ac).2.symm
      obtain rfl := (load64_ok.mp l6).2.symm
      obtain rfl := (reads od).symm
      obtain rfl := (require_ok.mp rq').2.symm
      exact hole us hz go
    · rw [ite_eq_right k] at go ⊢
      exact hole us hz go
end

end PerpUpG0004.LpFeesMet
