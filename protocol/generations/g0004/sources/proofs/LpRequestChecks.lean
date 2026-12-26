/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Checks on the theorems of LpRequested.lean: their premises about the entry hold together in a concrete state (`request_met`),
  and `executeLpRequest` as a whole is accepted from it. LpRequestRuns.lean has the variants. The stand-in for the Token program and
  Core is that of LpRedeemChecks.lean. The `#guard` lines execute the compiled Lean; that a run succeeds is a test by evaluation,
  not a proof.
-/
import PerpUpG0004.LpRedeemChecks
import PerpUpG0004.LpRequested

set_option autoImplicit false
set_option maxRecDepth 8000

namespace PerpUpG0004.LpRequestChecks

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper PerpUpG0004.LpRequested
open PerpUpG0004.LpRedeemChecks
open PerpUpG0004.LpCollected (role)
open PerpUpG0004.CallFrame (Sized Spaced)
open PerpUpG0004.CurveChecks
  (Words arr prog base putKey programId programBytes userKey holdingKey payoutKey feeKey derived room sized_all recorded_as put_mem
  after)
open PerpUpG0004.LpCollectChecks (bump hashed lotAddress)
open PerpUpG0004.LpFeeChecks (coreBytes)

/-! ### The state: that of LpRedeemChecks.lean, with the records that the checks of the function read -/

def requestAddress (r nonce : UInt64) : SolanaM Words := do
  let s ← stackAlloc recordBlock
  requestSeeds s (base 1 + 8) (r + Req.user) nonce.toUInt32
  storeU8 s 4 bump
  hashed s 4

/-- The pool names its accounts, the request its pool, its owner and the owner's accounts, and the lot is reserved for the request.
    The nonce is 5. -/
def records (leg : UInt8) : SvmState :=
  let s := patched leg
  let p := base 1 + 88
  let r := base 14 + 88
  let d := base 20 + 88
  let pool := (s.readU64 (base 1 + 8), s.readU64 (base 1 + 16), s.readU64 (base 1 + 24), s.readU64 (base 1 + 32))
  let s := putKey (putKey s (p + Pool.shareMint) shareKey) (p + Pool.market) marketKey
  let s := putKey (putKey s (p + Pool.portfolio) (0x3333, 1, 2, 3)) (p + Pool.feed) (0x4444, 1, 2, 3)
  let s := putKey (putKey s (p + Pool.feeEscrow) feeKey) (p + Pool.mintRef) (0x8888, 1, 2, 3)
  let s := putKey (putKey s (p + Pool.depositEscrow) (0x1818, 1, 2, 3)) (p + Pool.shareEscrow) (0x1919, 1, 2, 3)
  let s := putKey (putKey s (r + Req.pool) pool) (r + Req.user) userKey
  let s := putKey (putKey s (r + Req.quoteAcc) payoutKey) (r + Req.shareAcc) holdingKey
  let s := (s.writeU32 (r + Req.nonce) 5).writeU8 (r + Req.bump) bump
  let s := putKey (putKey s (d + Lot.pool) pool) (d + Lot.holder) userKey
  let s := (s.writeU64 (d + Lot.start) 5).writeU8 (d + Lot.bump) bump
  let s := putKey s (base 14 + 8) (derived (requestAddress r 5) s)
  putKey s (base 20 + 8) (derived (lotAddress d) s)

/-- The kind is written behind the records, for `asking_kind`. -/
def recorded (leg : UInt8) : SvmState := (records leg).writeU8 (base 14 + 88 + Req.kind) 1

/-- The first words of the addresses of the request and of the lot, as the program derives them. -/
def requestWord : UInt64 := 3778967445974262913
def lotWord : UInt64 := 2155856344064311463
#guard (recorded 1).readU64 (base 14 + 8) == requestWord && (recorded 1).readU64 (base 20 + 8) == lotWord

/-- Written last, as in LpRedeemChecks.lean, with these two words and the first of account 17's key behind. -/
def lasts : List (UInt64 × UInt64) := finals ++ [(base 14 + 8, requestWord), (base 20 + 8, lotWord), (base 17 + 8, 0xcccc)]
def head (i : UInt64) : UInt64 := if i = 14 then requestWord else if i = 20 then lotWord else if i = 17 then 0xcccc else first i

/-- The rest of the state besides its memory: slot 1,001, and for every account the length in its header as the recorded one. -/
def enter (s : SvmState) : SvmState :=
  { s with
    callerProgramId := programBytes, stackSp := 0x200004000, cpiHandler := programs, linkedCalleeProgs := [coreBytes], slot := 1001,
    unixTimestamp := 2010, callerSlotOrigDataLens := fun y => some (s.readU64 (y + 80)) }

/-- The state at the entry of the function: a market with this byte as the first of the pool's position in it. -/
def asking (leg : UInt8) : SvmState := enter (GraduationProofs.put (recorded leg) lasts)

/-- The accounts whose keys the premises compare. -/
def named : List UInt64 := 17 :: compared

/-! ### The run -/

def ask (count : UInt64) (s : SvmState) : SvmStep Unit := executeLpRequest arr prog count s

/- Priced, with the outcome of LpRedeemChecks.lean: all 200 shares are paid with 1,172. -/
#guard after (ask 21 (asking 1)) fun t => holds 5803 260 1172 0 0 t && ended 0 t && t.readU64 (base 20 + 88) == 0

/-! ### The premises can be met -/

theorem enter_is (s : SvmState) : (enter s).stackSp = 0x200004000 ∧ (∀ y, (enter s).callerSlotOrigDataLens y =
    some ((enter s).readU64 (y + 80))) ∧ ∀ a, (enter s).mem a = s.mem a := ⟨rfl, fun _ => rfl, fun _ => rfl⟩

theorem asking_is (leg : UInt8) : (asking leg).stackSp = 0x200004000 ∧ (∀ y, (asking leg).callerSlotOrigDataLens y =
    some ((asking leg).readU64 (y + 80))) ∧ ∀ a, (asking leg).mem a = (GraduationProofs.put (recorded leg) lasts).mem a := by
  unfold asking
  exact enter_is _

theorem asking_kind (leg : UInt8) : (asking leg).readU8 (base 14 + 88 + Req.kind) = 1 := by
  refine ((asking_is leg).2.2 _).trans ((put_mem lasts _ (fun w m => ?_) _).trans ?_)
  · have all : ∀ w ∈ lasts, w.1.toNat + 8 < 2 ^ 64 ∧ ((base 14 + 88 + Req.kind).toNat < w.1.toNat ∨ w.1.toNat + 8 ≤
      (base 14 + 88 + Req.kind).toNat) := by decide +kernel
    exact all w m
  · unfold recorded
    generalize records leg = x
    simp [SvmState.writeU8]

/-- The list of the state names the accounts of the checks. -/
theorem asking_lists (leg : UInt8) : ∀ i ∈ all21, role (asking leg) arr i = base i := by
  obtain ⟨-, -, mem'⟩ := asking_is leg
  generalize asking leg = s at mem' ⊢
  have small : ∀ w ∈ lasts, w.1.toNat + 8 < 2 ^ 64 := by decide +kernel
  intro i m
  simp only [all21, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;>
    exact (read64_same (by decide) fun y _ _ => mem' y).trans (GraduationProofs.word (by decide +kernel) (by decide) small)

/-- The premises of `request_orders` and of what follows from it (`LpRequested.Accepted`, except that the run succeeds, which a
    `#guard` above evaluates) hold together in a concrete state. -/
theorem request_met (leg : UInt8) : Entry room (asking leg) arr prog 21 ∧ Payees (asking leg) arr := by
  obtain ⟨sp', record, mem'⟩ := asking_is leg
  have kind := asking_kind leg
  have slots := asking_lists leg
  generalize asking leg = s at sp' record mem' kind slots ⊢
  have small : ∀ w ∈ lasts, w.1.toNat + 8 < 2 ^ 64 := by decide +kernel
  have at' {q x : UInt64} (e : GraduationProofs.seen q lasts none = some x) (fits : q.toNat + 8 ≤ 2 ^ 64) : s.readU64 q = x :=
    (read64_same fits fun y _ _ => mem' y).trans (GraduationProofs.word e fits small)
  have sp : s.stackSp.toNat = 0x200004000 := by rw [sp']; rfl
  have mem (i : UInt64) (l : i.toNat < 21) : i ∈ all21 := by
    have all : ∀ k < 21, UInt64.ofNat k ∈ all21 := by decide
    have m := all i.toNat l
    rwa [UInt64.ofNat_toNat] at m
  have names : ∀ i ∈ named, s.readU64 (base i + 8) = head i := by
    intro i m
    simp only [named, compared, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact at' (by decide +kernel) (by decide)
  have sized : ∀ i ∈ all21, Sized room s (base i) := fun i m => by
    have all : ∀ i ∈ all21, i ∈ sizes.map Prod.fst := by simp [all21, sizes]
    obtain ⟨w, mw, rfl⟩ := List.mem_map.mp (all i m)
    exact sized_all (l := lasts) (sizes := sizes) record at' (by decide +kernel) w mw
  have slot (i : UInt64) (l : i.toNat < 21) : role s arr i = base i := slots i (mem i l)
  have acc (i : UInt64) (l : i.toNat < 32) : Account (base i) := by
    have e := base_at i l
    have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
    exact ⟨by omega, by omega⟩
  have spaced : Spaced room s arr 21 := fun i j li lj => by
    rw [show s.readU64 _ = _ from slot i li, show s.readU64 _ = _ from slot j lj]; exact apart i j (by omega) (by omega)
  have differ {x j : UInt64} (all : (decide (x.toNat < 21 ∧ j.toNat < 21 ∧ x ∈ named ∧ j ∈ named ∧ head x ≠ head j)) = true) :
      readPubkey s (role s arr x + 8) ≠ readPubkey s (role s arr j + 8) := fun same => by
    obtain ⟨lx, lj, mx, mj, ne⟩ := of_decide_eq_true all
    rw [slot x lx, slot j lj] at same
    exact ne ((names x mx).symm.trans ((congrArg (·.w0) same).trans (names j mj)))
  have key {x : UInt64} {js : List UInt64} (all : js.all (fun j => decide (x.toNat < 21 ∧ j.toNat < 21 ∧ x ∈ named ∧
      j ∈ named ∧ head x ≠ head j)) = true) : CallRules.KeyApart s arr x js := fun j m =>
    differ (List.all_eq_true.mp all j m)
  refine ⟨⟨⟨by rw [sp]; decide, by decide, fun i l => by rw [show s.readU64 _ = _ from slot i l]; exact acc i (by omega),
      fun i j li lj => (spaced i j li lj).1⟩, fun i l => by
        rw [show s.readU64 _ = _ from slot i l]; exact sized i (mem i l), spaced,
    by rw [sp]; decide, ⟨by rw [sp]; decide, by decide⟩, by rw [slot 14 (by decide), kind]; decide, fun n => absurd rfl n,
    ⟨key (by decide), key (by decide), key (by decide), key (by decide), key (by decide), key (by decide), ?_⟩⟩,
    ⟨key (by decide), key (by decide), key (by decide)⟩⟩
  intro i mi j mj same
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mi mj
  rcases mi with rfl | rfl | rfl <;> rcases mj with rfl | rfl | rfl <;> first
    | exact absurd same (differ (by decide))
    | rfl

end PerpUpG0004.LpRequestChecks
