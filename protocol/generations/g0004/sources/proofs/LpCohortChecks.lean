/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Checks on the theorems of LpCohortSettled.lean: their premises hold together in a concrete state (`cohort_met`), the
  settlement is accepted from it, and broken versions contradict the conclusions. The stand-in below moves balances as the
  orders name them and writes length and owner of the new account; it does nothing else that Core or the System program do.
  The `#guard` lines execute the compiled Lean of the instruction: that the runs succeed is a test by evaluation, not a proof.
-/
import PerpUpG0004.LpFeeChecks
import PerpUpG0004.LpCohortSettled

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.LpCohortChecks

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper PerpUpG0004.LpCohortSettled
open PerpUpG0004.LpCollected (role held Covered unpaid)
open PerpUpG0004.LpFeeCalls (acct)
open PerpUpG0004.LpCohortCalls (acct_role)
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Sized Lengths Beside Spaced)
open PerpUpG0004.CurveChecks (Words arr prog base putKey account holding tokenProgram quoteMint programId programBytes escrowKey feeKey mintKey payerKey derived word
  room sized_all recorded_as after refused)
open PerpUpG0004.LpCollectChecks (bump poolAddress hashed recordAddress poolWord)
open PerpUpG0004.LpFeeChecks (moves adding coreProgram dexKey coreBytes)

/-! ### A stand-in for Core and the System program -/

/-- The words added: a transfer (12 bytes, 2) and an allocation (12 bytes, 8), an assignment (36 bytes), a claim (17), which pays 40, a
    refresh (10), which changes nothing, and Core's withdrawal (7). The other orders are those of the fee settlement. -/
def acts (m : UInt64 → UInt8) (inv : CpiInvocation) : List (UInt64 × UInt64) :=
  let at' (i : UInt64) := word m (inv.metasPtr + 16 * i) - 8
  let op := m inv.dataPtr
  let amount := word m (inv.dataPtr + 1)
  if inv.dataLen == 12 then
    let x := word m (inv.dataPtr + 4)
    if op == 2 then [(at' 0 + 72, 0 - x), (at' 1 + 72, x)] else [(at' 0 + 80, x)] ++ (inv.infos.map fun i => (i.infoPtr + 16, x))
  else if inv.dataLen == 36 then [0, 8, 16, 24].map fun o => (at' 0 + 40 + o, word m (inv.dataPtr + 4 + o))
  else if op == 17 then [(at' 1 + 88 + Pfl.capital, 40)]
  else if op == 10 then []
  else if op == 7 then [(at' 1 + 88 + Pfl.capital, 0 - amount), (at' 3 + 88 + tokenAmount, amount), (at' 5 + 88 + tokenAmount, 0 - amount)]
  else moves m inv

def programs : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8) := adding acts

/-! ### The state. Account `i` of the instruction is `base i`; the program id lies at `base 17`, the instruction data at `base 18`. -/

def program : UInt64 := base 17
def data : UInt64 := base 18
def vaultKey : Words := (VAULT_0, VAULT_1, VAULT_2, VAULT_3)

def rewardAddress : SolanaM Words := do
  let s ← stackAlloc recordBlock
  seedStart s rewardTag bump (base 1 + 8)
  hashed s 2

/-- The accounts of the settlement, before the words of `finals`. The market has the first place of the portfolio. -/
def built : SvmState :=
  let s : SvmState := { mem := fun _ => 0, cpiHandler := programs }
  let s := putKey (putKey s prog programId) program programId
  let p := base 1 + 88
  let s := account s 0 1 payerKey (0, 0, 0, 0) 0
  let s := account s 1 0 (0, 0, 0, 0) programId poolSize
  let s := ((s.writeU64 p poolMagic).writeU8 (p + Pool.bump) bump).writeU8 (p + Pool.rewardBump) bump
  -- the key of the coin stands in for that of the curve
  let s := putKey (putKey s (p + Pool.mint) mintKey) (p + Pool.curve) mintKey
  let pool := derived (poolAddress p) s
  let s := putKey s (base 1 + 8) pool
  let reward := derived rewardAddress s
  let s := account s 2 0 (0x7777, 1, 2, 3) tokenProgram 82
  let s := account s 3 0 (0x2222, 1, 2, 3) coreProgram marketSize
  let s := putKey s (base 3 + 88 + Mkt.rewardRecipient) reward
  let s := account s 4 0 (0x3333, 1, 2, 3) coreProgram portfolioSize
  let s := account s 5 0 (0x4444, 1, 2, 3) (0x4445, 0, 0, 0) priceSize
  let s := account s 6 0 reward (0, 0, 0, 0) 0
  let s := holding s 7 feeKey quoteMint pool 0
  let s := account s 8 0 dexKey coreProgram 0
  let s := holding s 9 vaultKey quoteMint dexKey 0
  let s := account s 10 0 quoteMint tokenProgram 82
  let s := account s 11 0 tokenProgram (0, 0, 0, 0) 0
  let s := account s 12 0 coreProgram (0, 0, 0, 0) 0
  let s := account s 13 0 (0x8888, 1, 2, 3) (0x4445, 0, 0, 0) referenceSize
  let s := holding s 14 escrowKey quoteMint pool 0
  let s := account s 15 0 (derived (recordAddress (base 1) 7) s) (0, 0, 0, 0) 0
  let s := account s 16 0 (0, 0, 0, 0) (0, 0, 0, 0) 0
  let s := putKey (putKey (putKey s (p + Pool.shareMint) (0x7777, 1, 2, 3)) (p + Pool.market) (0x2222, 1, 2, 3)) (p + Pool.portfolio) (0x3333, 1, 2, 3)
  let s := putKey (putKey (putKey s (p + Pool.feed) (0x4444, 1, 2, 3)) (p + Pool.mintRef) (0x8888, 1, 2, 3)) (p + Pool.feeEscrow) feeKey
  let s := putKey s (p + Pool.releaseEscrow) escrowKey
  (putKey s (base 4 + 88 + Pfl.legs + Leg.market) (0x2222, 1, 2, 3)).writeU8 (base 4 + 88 + Pfl.legs + Leg.side) 1

/-- The first word of the address of the epoch record, as computed above. -/
def recordWord : UInt64 := 7257009845299656040

def all17 : List UInt64 := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]

/-- The accounts whose keys the premises compare, and the first words of these keys. -/
def compared : List UInt64 := [0, 1, 2, 3, 4, 7, 9, 14, 15]
def first (i : UInt64) : UInt64 :=
  if i = 0 then 0x5678 else if i = 1 then poolWord else if i = 2 then 0x7777 else if i = 3 then 0x2222 else if i = 4 then 0x3333 else if i = 7 then 0xffff
  else if i = 9 then VAULT_0 else if i = 14 then 0xdddd else recordWord

/-- The data length of every account at the entry. The address of the record holds no data yet. -/
def sizes : List (UInt64 × UInt64) :=
  [(0, 0), (1, poolSize), (2, 82), (3, marketSize), (4, portfolioSize), (5, priceSize), (6, 0), (7, tokenSize), (8, 0),
    (9, tokenSize), (10, 82), (11, 0), (12, 0), (13, referenceSize), (14, tokenSize), (15, 0), (16, 0)]

/-- Written last, so that the theorem below reads them without unfolding the whole state: the list of the accounts, their data
    lengths, the keys that must differ, and the amounts. -/
def finals : List (UInt64 × UInt64) :=
  all17.map (fun i => (arr + 8 * i, base i)) ++
  sizes.map (fun w => (base w.1 + 80, w.2)) ++
  compared.map (fun i => (base i + 8, first i)) ++
  [(base 3 + 88 + Mkt.marketId, 7), (base 1 + 88 + Pool.marketId, 7),
   (base 3 + 88 + Mkt.dex, DEX_0), (base 3 + 88 + Mkt.dex + 8, DEX_1), (base 3 + 88 + Mkt.dex + 16, DEX_2), (base 3 + 88 + Mkt.dex + 24, DEX_3),
   (base 3 + 88 + Mkt.rewardAccrued, 1003), (base 3 + 88 + Mkt.buffer, 0), (base 1 + 88 + Pool.feeCarry, 6000),
   (base 1 + 88 + Pool.treasuryHeld, 50), (base 1 + 88 + Pool.settledUnpaid, 500), (base 1 + 88 + Pool.lockedShares, 100), (base 1 + 88 + Pool.lockEpoch, 7),
   (base 2 + 88 + mintSupply, 900), (base 4 + 88 + Pfl.capital, 5000), (base 4 + 88 + Pfl.lockedMm, 57), (base 15 + 72, 1200000), (data + 1, 1200000),
   (base 7 + 88 + tokenAmount, 60), (base 14 + 88 + tokenAmount, 600), (base 9 + 88 + tokenAmount, 9000)]

def patched (status leg : UInt8) : SvmState :=
  ((built.writeU32 (base 3 + 88) marketMagic).writeU8 (base 3 + 88 + Mkt.status) status).writeU8 (base 4 + 88 + Pfl.legs + Leg.active) leg

/-- A market with this status; without a leg, the pool has no position in it. The state records for every
    account the length in its header. -/
def world (status leg : UInt8) : SvmState :=
  let s := GraduationProofs.put (patched status leg) finals
  { s with
    callerProgramId := programBytes, stackSp := 0x200004000, cpiHandler := programs, linkedCalleeProgs := [coreBytes],
    callerSlotOrigDataLens := fun y => some (s.readU64 (y + 80)) }

/-- The market is resolved and the pool has a position in it. -/
def cohortWorld : SvmState := world 2 1

#guard built.readU64 (base 1 + 8) == poolWord && built.readU64 (base 15 + 8) == recordWord
#guard sizes.all fun w => built.readU64 (base w.1 + 80) == w.2

/-! ### The premises can be met -/

theorem world_is : cohortWorld.stackSp = 0x200004000 ∧ (∀ y, cohortWorld.callerSlotOrigDataLens y = some
    (cohortWorld.readU64 (y + 80))) ∧
    ∀ a, cohortWorld.mem a = (GraduationProofs.put (patched 2 1) finals).mem a := by
  unfold cohortWorld world
  exact ⟨rfl, recorded_as (GraduationProofs.put (patched 2 1) finals) _ _ _ _, fun _ => rfl⟩

theorem base_at (i : UInt64) (l : i.toNat < 32) : (base i).toNat = 0x400000000 + 0x8000 * i.toNat := by
  unfold base
  rw [UInt64.toNat_add, UInt64.toNat_mul]; simp; omega

theorem apart (i j : UInt64) (li : i.toNat < 32) (lj : j.toNat < 32) : Beside room (base i) (base j) := by
  have ei := base_at i li; have ej := base_at j lj
  unfold Beside Aside room
  by_cases e : i = j
  · subst e; exact ⟨.inl rfl, fun l => absurd l (Nat.lt_irrefl _)⟩
  · have n : i.toNat ≠ j.toNat := fun h => e (UInt64.toNat_inj.mp h)
    omega

/-- What the theorem below reads in the state. -/
theorem world_reads : (∀ i ∈ all17, role cohortWorld arr i = base i) ∧ (∀ i ∈ compared, cohortWorld.readU64 (base i + 8) = first i) ∧
    (unpaid cohortWorld (base 1) = 500 ∧ held cohortWorld (base 14) = 600) ∧ ∀ i ∈ all17, Sized room cohortWorld (base i) := by
  obtain ⟨-, record, mem⟩ := world_is
  generalize cohortWorld = s at record mem ⊢
  have at' {q x : UInt64} (e : GraduationProofs.seen q finals none = some x) (fits : q.toNat + 8 ≤ 2 ^ 64) : s.readU64 q = x :=
    (read64_same fits fun y _ _ => mem y).trans (GraduationProofs.word e fits (by decide +kernel))
  have slots : ∀ i ∈ all17, role s arr i = base i := by
    intro i m
    simp only [all17, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact at' (by decide) (by decide)
  have names : ∀ i ∈ compared, s.readU64 (base i + 8) = first i := by
    intro i m
    simp only [compared, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact at' (by decide) (by decide)
  refine ⟨slots, names, ⟨at' (by decide) (by decide), at' (by decide) (by decide)⟩, fun i m => ?_⟩
  have all : ∀ i ∈ all17, i ∈ sizes.map Prod.fst := by simp [all17, sizes]
  obtain ⟨w, mw, rfl⟩ := List.mem_map.mp (all i m)
  exact sized_all (l := finals) (sizes := sizes) record at' (by decide +kernel) w mw

/-- What `world_reads` finds in a state is enough for the premises. -/
theorem premises_of {s : SvmState} (sp' : s.stackSp = 0x200004000) (slots : ∀ i ∈ all17, role s arr i = base i)
    (names : ∀ i ∈ compared, s.readU64 (base i + 8) = first i) (sized : ∀ i ∈ all17, Sized room s (base i)) :
    Input s arr 17 ∧ 8192 ≤ s.stackSp.toNat ∧ Near s program ∧ Lengths room s arr 17 ∧ Layout room s arr data program := by
  have sp : s.stackSp.toNat = 0x200004000 := by rw [sp']; rfl
  have mem (i : UInt64) (l : i.toNat < 17) : i ∈ all17 := by
    have all : ∀ k < 17, UInt64.ofNat k ∈ all17 := by decide
    have m := all i.toNat l
    rwa [UInt64.ofNat_toNat] at m
  have slot (i : UInt64) (l : i.toNat < 17) : role s arr i = base i := slots i (mem i l)
  have acc (i : UInt64) (l : i.toNat < 32) : Account (base i) := by
    have e := base_at i l
    have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
    exact ⟨by omega, by omega⟩
  have spaced : Spaced room s arr 17 := fun i j li lj => by
    rw [show s.readU64 _ = _ from slot i li, show s.readU64 _ = _ from slot j lj]; exact apart i j (by omega) (by omega)
  have out (k : UInt64) (l : 17 ≤ k.toNat ∧ k.toNat < 32) (i : UInt64) (li : i.toNat < 17) : Beside room (role s arr i) (base k) ∧ base k ≠ role s arr i := by
    rw [slot i li]
    refine ⟨apart i k (by omega) l.2, fun e => ?_⟩
    have := congrArg UInt64.toNat e
    rw [base_at k l.2, base_at i (by omega)] at this
    omega
  have key {x : UInt64} {js : List UInt64} (lx : x.toNat < 17) (mx : x ∈ compared) (all : js.all (fun j => decide (j.toNat < 17 ∧ j ∈ compared ∧ first x ≠ first j)) = true) : KeyApart s arr x js := by
    intro j m same
    obtain ⟨lj, mj, ne⟩ := of_decide_eq_true (List.all_eq_true.mp all j m)
    rw [show s.readU64 _ = _ from slot x lx, show s.readU64 _ = _ from slot j lj] at same
    exact ne ((names x mx).symm.trans ((congrArg (·.w0) same).trans (names j mj)))
  refine ⟨⟨by rw [sp]; decide, by decide, fun i l => by rw [show s.readU64 _ = _ from slot i l]; exact acc i (by omega), fun i j li lj => (spaced i j li lj).1⟩,
    by rw [sp]; decide, ⟨by rw [sp]; decide, by decide⟩,
    fun i l => by rw [show s.readU64 _ = _ from slot i l]; exact sized i (mem i l),
    ⟨spaced, ⟨acc 18 (by decide), out 18 (by decide)⟩, ⟨acc 17 (by decide), out 17 (by decide)⟩,
      key (by decide) (by decide) (by decide), key (by decide) (by decide) (by decide),
      key (by decide) (by decide) (by decide), key (by decide) (by decide) (by decide),
      key (by decide) (by decide) (by decide), key (by decide) (by decide) (by decide)⟩⟩

/-- The premises of `settle_cohort_orders` and of what follows from it (`Accepted`, except that the run succeeds, which a
    `#guard` below evaluates) hold together in `cohortWorld`, and so do those about the release escrow. -/
theorem cohort_met : Input cohortWorld arr 17 ∧ 8192 ≤ cohortWorld.stackSp.toNat ∧ Near cohortWorld program ∧
    Lengths room cohortWorld arr 17 ∧ Layout room cohortWorld arr data program ∧
    Covered cohortWorld (role cohortWorld arr 1) (role cohortWorld arr 14) ∧ held cohortWorld (role cohortWorld arr 14) = 600 := by
  obtain ⟨slots, names, words, sized⟩ := world_reads
  obtain ⟨a, b, c, d, e⟩ := premises_of world_is.1 slots names sized
  refine ⟨a, b, c, d, e, ?_, ?_⟩
  · unfold Covered
    rw [slots 1 (by decide), slots 14 (by decide), words.1, words.2]
    decide
  · rw [slots 14 (by decide)]; exact words.2

/-! ### The settlement is accepted, and broken ones contradict the conclusions -/

def settle (s : SvmState) : SvmStep Unit := settleLocked arr data program s

/-- What a settlement with the payment `pay` leaves that began with the pool's capital at `free` after the fee settlement. `holds`
    also checks the fixture's record lamports. -/
def holds (free pay : UInt64) (s t : SvmState) : Bool :=
  let p := base 1 + 88
  let e := base 15 + 88
  t.readU64 e == epochEndMagic && t.readU64 (e + End.epoch) == 7 && t.readU64 (e + End.shares) == 100 && t.readU64 (e + End.payment) == pay &&
  t.readU64 (p + Pool.lockedShares) == 0 && t.readU64 (p + Pool.lockEpoch) == 8 && (unpaid t (base 1)).toNat == (unpaid s (base 1)).toNat + pay.toNat &&
  (held t (base 14)).toNat == (held s (base 14)).toNat + pay.toNat && t.readU64 (base 4 + 88 + Pfl.capital) == free - pay &&
  t.readU64 (base 2 + 88 + mintSupply) == 900 && t.readU64 (base 15 + 72) == 1200000

/-- `owned` checks the length and first owner word. -/
def owned (t : SvmState) : Bool := t.readU64 (base 15 + 80) == epochEndSize && t.readU64 (base 15 + 40) == programId.1

/- Six orders: the claim, which pays 40, two of the fee settlement, 803 of them for the pool, two for the record, whose
   address holds its lamports already, and the payment: a tenth of 5,843 and the locked margin of 57. -/
#guard after (settle cohortWorld) fun t => holds 5843 590 cohortWorld t && owned t

/-- An active market without a position, no reward, and an address for the record that holds no lamports: a transfer, two
    orders for the record, and the payment. -/
def quiet : SvmState := ((world 0 0).writeU64 (base 3 + 88 + Mkt.rewardAccrued) 0).writeU64 (base 15 + 72) 0
#guard after (settle quiet) fun t => holds 5000 505 quiet t && owned t

/- A called program that accepts and moves nothing is refused by the look at the balances. -/
#guard refused (settle { quiet with cpiHandler := fun m _ => (0, m) })

/- Why the theorems do not say how long the record is or who owns it: a stand-in that neither allocates nor assigns it, unlike the
   System program, is accepted. -/
#guard after (settle { quiet with cpiHandler := fun m i => if i.dataLen == 36 || i.dataLen == 12 && m i.dataPtr == 8 then (0, m) else programs m i }) fun t =>
  holds 5000 505 quiet t && t.readU64 (base 15 + 80) == 0 && t.readU64 (base 15 + 40) == 0

/- Why `Pending` names the pointers of the block: two states with the same account memory, whose blocks name different accounts as
   portfolio, give the pending profits 20 and 0. Only the first has the pointers of the entry. -/
def gaining : SvmState := cohortWorld.writeU64 (base 4 + 88 + Pfl.legs + Leg.profit) 20
def portfolioSlot : UInt64 := arr + 8 + 8 * Blk.portfolio
def elsewhere : SvmState := gaining.writeU64 portfolioSlot (base 5)
def profitIn (s : SvmState) (x : UInt64) : Bool := match pendingProfit (arr + 8) s with | .ok y _ => y == x | .err _ _ => false
#guard profitIn gaining 20 && profitIn elsewhere 0
example : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → elsewhere.mem x = gaining.mem x := fun x l =>
  (wrote64 gaining (p := portfolioSlot) (v := base 5) (by decide)).mem x (.inr (Nat.le_trans (by decide) l))
example : ¬ ∃ r : SvmState, r.mem = elsewhere.mem ∧ ∀ i : UInt64, i.toNat < 13 → acct r (arr + 8) i = acct cohortWorld (arr + 8) i := by
  rintro ⟨r, m, h⟩
  have a : acct r (arr + 8) Blk.portfolio = base 5 :=
    (read64_same (s := elsewhere) (by decide) fun y _ _ => congrFun m y).trans (SvmState.readU64_writeU64_same ..)
  have b : acct cohortWorld (arr + 8) Blk.portfolio = base 4 := (acct_role cohortWorld arr Blk.portfolio).trans (world_reads.1 4 (by decide))
  exact absurd (a.symm.trans ((h _ (by decide)).trans b)) (by decide)

/- Why the sum of balance and payment is a premise: this stand-in, unlike the Token program, lets a balance pass 2^64. The words then
   agree modulo 2^64, the run is accepted, and the escrow no longer covers what is unpaid. -/
def full : SvmState := quiet.writeU64 (base 14 + 88 + tokenAmount) 0xffffffffffffffff
#guard after (settle full) fun t => held t (base 14) == 504 && decide ((held t (base 14)).toNat < (unpaid t (base 1)).toNat)

/-- Broken: the shares stay locked. -/
def settleForgets (s : SvmState) : SvmStep Unit := (settleLocked arr data program >>= fun _ => storeU64 (base 1 + 88) Pool.lockedShares 100) s
#guard after (settleForgets quiet) fun t => !holds 5000 505 quiet t

end PerpUpG0004.LpCohortChecks
