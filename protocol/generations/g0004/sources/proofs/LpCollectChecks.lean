/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Checks on the theorems of LpCollected.lean: their premises hold together in a concrete state (`collecting_met`), the
  collection is accepted from it, and broken versions contradict the conclusions. The world and the stand-in for the Token
  program are those of CurveChecks.lean. The `#guard` lines execute the compiled Lean of the instruction: that the runs
  succeed is a test by evaluation, not a proof.
-/
import PerpUpG0004.CurveChecks
import PerpUpG0004.LpCollected

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.LpCollectChecks

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper PerpUpG0004.LpCollected
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Lengths Spaced)
open PerpUpG0004.CurveChecks (Words arr prog base putKey putWords account holding tokenProgram quoteMint programId programBytes userKey escrowKey payoutKey mintKey
  derived token room sized_all recorded_as place slot_at put_mem laid_out after refused)

/-- The accounts in the order of the instruction, by their place in the world: 0 holder, 1 pool, 2 lot, 3 epoch record, 5 release
    escrow, 6 the holder's quote account, 4 quote mint, 8 Token program. -/
def roles : List UInt64 := [0, 1, 2, 3, 5, 6, 4, 8]

/-! ### The addresses of the three records, as the program derives them -/

def read (p : UInt64) : SolanaM Words := do
  return (← loadU64 p 0, ← loadU64 p 8, ← loadU64 p 16, ← loadU64 p 24)

/-- The hash of the first `n` seeds of a block, the bump and the program, as `seedsDiff` and `requireStored` take it. -/
def hashed (s n : UInt64) : SolanaM Words := do
  storeU64 s 8 0x446d6172676f7250
  storeU64 s 16 0x6441646576697265
  storeU32 s 24 0x73657264
  storeU8 s 28 0x73
  part (s + 32) n (s + 4) 1
  part (s + 32) (n + 1) prog 32
  part (s + 32) (n + 2) (s + 8) 21
  let _ ← sysSha256 (s + 32) (n + 3) (s + 176)
  read (s + 176)

def bump : UInt8 := 254

def poolAddress (p : UInt64) : SolanaM Words := do
  let s ← stackAlloc recordBlock
  seedStart s poolTag bump (p + Pool.curve)
  part (s + 32) 2 (p + Pool.epoch) 2
  hashed s 3

def lotAddress (d : UInt64) : SolanaM Words := do
  let s ← stackAlloc recordBlock
  lotSeeds s (d + Lot.pool) (d + Lot.holder) 0
  storeU8 s 4 bump
  hashed s 4

/-- The address of an epoch's record. It fails if the search does, so that `derived` then gives no address but zeros. -/
def recordAddress (pool epoch : UInt64) : SolanaM Words := do
  let s ← stackAlloc recordBlock
  epochEndSeeds s (pool + 8) epoch
  SolanaM.require ((← sysTryFindProgramAddress (s + 32) 3 prog (s + 176) (s + 224)) == 0) 1
  read (s + 176)

/-! ### The state -/

/-- The lot holds the shares 100 to 400 of an epoch of 1,000 shares that was paid 777. -/
def built : SvmState :=
  let s : SvmState := { mem := fun _ => 0, cpiHandler := token }
  let s := putKey s prog programId
  let s := account s 0 1 userKey (0, 0, 0, 0) 0
  let p := base 1 + 88
  let s := account s 1 0 (0, 0, 0, 0) programId poolSize
  let s := (s.writeU64 p poolMagic).writeU8 (p + Pool.bump) bump
  -- the key of the coin stands in for that of the curve
  let s := putKey (putKey (putKey s (p + Pool.mint) mintKey) (p + Pool.curve) mintKey) (p + Pool.releaseEscrow) escrowKey
  let pool := derived (poolAddress p) s
  let s := putKey s (base 1 + 8) pool
  let d := base 2 + 88
  let s := account s 2 0 (0, 0, 0, 0) programId lotSize
  let s := (putWords s [(d, lotMagic), (d + Lot.epoch, 3), (d + Lot.start, 100), (d + Lot.lock, 300)]).writeU8 (d + Lot.bump) bump
  let s := putKey (putKey s (d + Lot.pool) pool) (d + Lot.holder) userKey
  let s := putKey s (base 2 + 8) (derived (lotAddress d) s)
  let e := base 3 + 88
  let s := account s 3 0 (derived (recordAddress (base 1) 3) s) programId epochEndSize
  let s := putWords s [(e, epochEndMagic), (e + End.epoch, 3), (e + End.shares, 1000), (e + End.payment, 777)]
  let s := account s 4 0 quoteMint tokenProgram 82
  let s := holding s 5 escrowKey quoteMint pool 0
  let s := holding s 6 payoutKey quoteMint userKey 40
  account s 8 0 tokenProgram (0, 0, 0, 0) 0

/-- The first words of the addresses of the pool and of the epoch record, as computed above. -/
def poolWord : UInt64 := 10004732527894595278
def recordWord : UInt64 := 10349586788228385458

/-- The data length of every account, by its place in the world. -/
def sizes : List (UInt64 × UInt64) := [(0, 0), (1, poolSize), (2, lotSize), (3, epochEndSize), (4, 82), (5, tokenSize),
    (6, tokenSize), (8, 0)]

/-- Written last, so that the theorem below reads them without unfolding the whole state: the data lengths and two computed
    words, which `#guard`s compare, the keys of the two accounts that the transfer may write, the unpaid amount and the balance of
    the escrow. -/
def finals (balance : UInt64) : List (UInt64 × UInt64) :=
  sizes.map (fun w => (base w.1 + 80, w.2)) ++
  [(base 1 + 8, poolWord), (base 3 + 8, recordWord), (base 5 + 8, 0xdddd), (base 6 + 8, 0xeeee), (base 1 + 88 + Pool.settledUnpaid, 500),
   (base 5 + 88 + tokenAmount, balance)]

/-- The state records for every account the length in its header. -/
def world (balance : UInt64) : SvmState :=
  let s := GraduationProofs.put (place built 0 roles) (finals balance)
  { s with
    callerProgramId := programBytes, stackSp := 0x200001000, cpiHandler := token, callerSlotOrigDataLens := fun y =>
        some (s.readU64 (y + 80)) }

def collecting : SvmState := world 600

#guard built.readU64 (base 1 + 8) == poolWord && built.readU64 (base 3 + 8) == recordWord
#guard sizes.all fun w => built.readU64 (base w.1 + 80) == w.2

/-! ### The premises can be met -/

theorem world_is (balance : UInt64) : (world balance).stackSp = 0x200001000 ∧
    (∀ y, (world balance).callerSlotOrigDataLens y = some ((world balance).readU64 (y + 80))) ∧
    ∀ a, (world balance).mem a = (GraduationProofs.put (place built 0 roles) (finals balance)).mem a := by
  unfold world
  exact ⟨rfl, recorded_as (GraduationProofs.put (place built 0 roles) (finals balance)) _ _ _ _, fun _ => rfl⟩

/-- The premises of `collect_orders`, `collect_keeps_covered` and `collect_keeps_record` hold together in `collecting`, except
    that the run succeeds, which a `#guard` below evaluates. -/
theorem collecting_met : Input collecting arr 8 ∧ Near collecting prog ∧ 2048 ≤ collecting.stackSp.toNat ∧ Spaced room collecting arr 8 ∧
    Lengths room collecting arr 8 ∧ KeyApart collecting arr 1 [4, 5] ∧ KeyApart collecting arr 3 [4, 5] ∧
    role collecting arr 2 ≠ role collecting arr 4 ∧ Covered collecting (role collecting arr 1) (role collecting arr 4) := by
  obtain ⟨sp', record, mem⟩ := world_is 600
  change collecting.stackSp = _ at sp'
  change ∀ y, collecting.callerSlotOrigDataLens y = some (collecting.readU64 (y + 80)) at record
  change ∀ a, collecting.mem a = _ at mem
  generalize collecting = s at sp' record mem ⊢
  have sp : s.stackSp.toNat = 0x200001000 := by rw [sp']; rfl
  obtain ⟨-, -, inside⟩ := slot_at built 0 roles (by decide)
  have slot (i : UInt64) (l : i.toNat < roles.length) : s.readU64 (arr + 8 * i) = base roles[i.toNat] := by
    have := inside i.toNat l
    rw [Nat.zero_add, UInt64.ofNat_toNat] at this
    refine Eq.trans ?_ this
    have a : arr.toNat = 0x300000000 := rfl
    have n : roles.length = 8 := rfl
    have e : (arr + 8 * i).toNat = arr.toNat + 8 * i.toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_mul]; simp; omega
    refine read64_same (by omega) fun y _ m => (mem y).trans (put_mem (finals 600) y (fun w k => ?_) _)
    have all : ∀ w ∈ finals 600, w.1.toNat + 8 < 2 ^ 64 ∧ 0x400000000 ≤ w.1.toNat := by decide
    have low : y.toNat < 0x400000000 := by omega
    exact ⟨(all w k).1, Or.inl (Nat.lt_of_lt_of_le low (all w k).2)⟩
  have at' {q x : UInt64} (e : GraduationProofs.seen q (finals 600) none = some x) (fits : q.toNat + 8 ≤ 2 ^ 64) : s.readU64 q = x :=
    (read64_same fits fun y _ _ => mem y).trans (GraduationProofs.word (s := place built 0 roles) e fits (by decide))
  obtain ⟨inp, spaced⟩ := laid_out sp (by decide) (by simp [roles]) slot
  have sized : ∀ r ∈ roles, CallFrame.Sized room s (base r) := fun r m => by
    have all : ∀ r ∈ roles, r ∈ sizes.map Prod.fst := by simp [roles, sizes]
    obtain ⟨w, mw, rfl⟩ := List.mem_map.mp (all r m)
    exact sized_all (l := finals 600) (sizes := sizes) record at' (by decide +kernel) w mw
  have s1 : role s arr 1 = base 1 := slot 1 (by decide)
  have s2 : role s arr 2 = base 2 := slot 2 (by decide)
  have s3 : role s arr 3 = base 3 := slot 3 (by decide)
  have s4 : role s arr 4 = base 5 := slot 4 (by decide)
  have s5 : role s arr 5 = base 6 := slot 5 (by decide)
  have k1 : s.readU64 (base 1 + 8) = poolWord := at' (by decide) (by decide)
  have k3 : s.readU64 (base 3 + 8) = recordWord := at' (by decide) (by decide)
  have k5 : s.readU64 (base 5 + 8) = 0xdddd := at' (by decide) (by decide)
  have k6 : s.readU64 (base 6 + 8) = 0xeeee := at' (by decide) (by decide)
  have apart {x w : UInt64} (e : s.readU64 (x + 8) = w) (n : w ≠ 0xdddd ∧ w ≠ 0xeeee) :
      readPubkey s (x + 8) ≠ readPubkey s (base 5 + 8) ∧ readPubkey s (x + 8) ≠ readPubkey s (base 6 + 8) := by
    refine ⟨fun same => n.1 ?_, fun same => n.2 ?_⟩
    · exact e.symm.trans ((congrArg (·.w0) same).trans k5)
    · exact e.symm.trans ((congrArg (·.w0) same).trans k6)
  have keyed {i x w : UInt64} (r : role s arr i = x) (e : s.readU64 (x + 8) = w) (n : w ≠ 0xdddd ∧ w ≠ 0xeeee) : KeyApart s arr i [4, 5] := by
    intro j m
    have two := apart e n
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · rw [show s.readU64 (arr + 8 * i) = x from r, show s.readU64 (arr + 8 * 4) = base 5 from s4]; exact two.1
    · rw [show s.readU64 (arr + 8 * i) = x from r, show s.readU64 (arr + 8 * 5) = base 6 from s5]; exact two.2
  refine ⟨inp, ⟨by rw [sp]; decide, by decide⟩, by rw [sp]; decide, spaced,
    fun i l => by rw [slot i l]; exact sized _ (List.getElem_mem l), keyed s1 k1 (by decide), keyed s3 k3 (by decide),
    by rw [s2, s4]; decide, ?_⟩
  unfold Covered unpaid held
  rw [s1, s4, at' (q := base 1 + 88 + Pool.settledUnpaid) (x := 500) (by decide) (by decide), at' (q := base 5 + 88 + tokenAmount) (x := 600) (by decide) (by decide)]
  decide

/-! ### The collection is accepted, and broken ones contradict the conclusions -/

/-- 777 * 400 / 1000 less 777 * 100 / 1000, each rounded down. -/
def lotPart : UInt64 := 310 - 77

#guard dueOf collecting (base 2) (base 3) == lotPart

/-- What the theorems say about the pool, the escrow, the lot and the epoch record, and the balance of the holder's account
    after the stand-in's transfer, of which no theorem speaks. -/
def holds (s t : SvmState) : Bool :=
  (unpaid t (base 1)).toNat + lotPart.toNat == (unpaid s (base 1)).toNat &&
  (held t (base 5)).toNat + lotPart.toNat == (held s (base 5)).toNat && decide ((unpaid t (base 1)).toNat ≤ (held t (base 5)).toNat) &&
  t.readU64 (base 2 + 80) == 0 && t.readU64 (base 2 + 88) == 0 &&
  (List.range 40).all (fun i => t.mem (base 3 + 80 + UInt64.ofNat i) == s.mem (base 3 + 80 + UInt64.ofNat i)) && held t (base 6) == held s (base 6) + lotPart

#guard after (collectLocked arr prog collecting) (holds collecting)

/-- Broken: the record keeps the amount. -/
def collectForgets (arr program : UInt64) : SolanaM Unit := do
  let p ← lpPool (← acc arr 1) program
  let before ← loadU64 p Pool.settledUnpaid
  collectLocked arr program
  storeU64 p Pool.settledUnpaid before

#guard after (collectForgets arr prog collecting) fun t => !holds collecting t

/- A called program that accepts and moves nothing is refused by the look at the escrow. -/
#guard refused (collectLocked arr prog { collecting with cpiHandler := fun m _ => (0, m) })

/- Why `Covered` is a premise: the stand-in, unlike the Token program, pays out of an escrow that holds too little. The
    words then agree modulo 2^64, the run is accepted, and the balance has not fallen. -/
#guard after (collectLocked arr prog (world 100)) fun t => held t (base 5) == 100 - lotPart && !holds (world 100) t

end PerpUpG0004.LpCollectChecks
