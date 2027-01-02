/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Checks on the theorems of LpFeesSettled.lean: their premises hold together in a concrete state (`settling_met`), the
  settlement is accepted from it, and broken versions contradict the conclusions. The accounts are built with the helpers of
  CurveChecks.lean. The stand-in for Core below moves the balances of a claim, a deposit and a withdrawal and does nothing
  else that Core does. The `#guard` lines execute the compiled Lean of the function: that the runs succeed is a test by
  evaluation, not a proof.
-/
import PerpUpG0004.LpAddressChecks
import PerpUpG0004.LpFeesSettled

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.LpFeeChecks

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper PerpUpG0004.LpFeeCalls PerpUpG0004.LpFeesSettled
open PerpUpG0004.LpAccounts (held)
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Sized Beside)
open PerpUpG0004.CurveChecks (Words arr prog base putKey putWords account holding tokenProgram quoteMint programId programBytes escrowKey payoutKey feeKey mintKey
  derived word room sized_all recorded_as place slot_at put_mem laid_out after refused)
open PerpUpG0004.LpAddressChecks (bump poolAddress hashed poolWord)

/-! ### A stand-in for Core -/

/-- The memory `m` with these words added to the words at these places. -/
def sums (m : UInt64 → UInt8) (l : List (UInt64 × UInt64)) : List (UInt64 × UInt64) := l.map fun (p, v) => (p, word m p + v)
def laid (m : UInt64 → UInt8) (a : UInt64) : List (UInt64 × UInt64) → UInt8
  | [] => m a
  | (p, v) :: r => if p ≤ a ∧ a < p + 8 then (v >>> (8 * (a - p))).toUInt8 else laid m a r

/-- ClaimReward (21) and WithdrawBuffer (25) move the amount from the pot and the vault into the fourth account,
    DepositCollateral (6) from the fourth account into the vault and the capital of the second. -/
def moves (m : UInt64 → UInt8) (inv : CpiInvocation) : List (UInt64 × UInt64) :=
  let op := m inv.dataPtr
  let amount := word m (inv.dataPtr + 1)
  let data (i : UInt64) := word m (inv.metasPtr + 16 * i) - 8 + 88
  if op == 6 then [(data 1 + Pfl.capital, amount), (data 3 + tokenAmount, 0 - amount), (data 5 + tokenAmount, amount)]
  else [(data 1 + (if op == 21 then Mkt.rewardAccrued else Mkt.buffer), 0 - amount), (data 3 + tokenAmount, amount), (data 5 + tokenAmount, 0 - amount)]

/-- Accepts, and adds what `f` says. -/
def adding (f : (UInt64 → UInt8) → CpiInvocation → List (UInt64 × UInt64)) (m : UInt64 → UInt8) (inv : CpiInvocation) : UInt64 ×
    (UInt64 → UInt8) :=
  let l := sums m (f m inv)
  (0, fun a => laid m a l)

def core : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8) := adding moves

/-! ### The state. The account at position `i` of the pool block is `base i`; `base 13` is a token account of the pool
    outside the block. -/

def coreProgram : Words := (CORE_PROGRAM_0, CORE_PROGRAM_1, CORE_PROGRAM_2, CORE_PROGRAM_3)
def dexKey : Words := (DEX_0, DEX_1, DEX_2, DEX_3)

def rewardAddress : SolanaM Words := do
  let s ← stackAlloc recordBlock
  seedStart s rewardTag bump (base 0 + 8)
  hashed s 2

/-- The accounts of the settlement, before the words of `finals`. -/
def built : SvmState :=
  let s : SvmState := { mem := fun _ => 0, cpiHandler := core }
  let s := putKey s prog programId
  let p := base 0 + 88
  let s := account s 0 0 (0, 0, 0, 0) programId poolSize
  let s := ((s.writeU64 p poolMagic).writeU8 (p + Pool.bump) bump).writeU8 (p + Pool.rewardBump) bump
  -- the key of the coin stands in for that of the curve
  let s := putKey (putKey s (p + Pool.mint) mintKey) (p + Pool.curve) mintKey
  let pool := derived (poolAddress p) s
  let s := putKey s (base 0 + 8) pool
  let reward := derived rewardAddress s
  let s := account s 2 0 (0x2222, 1, 2, 3) coreProgram marketSize
  let s := putKey s (base 2 + 88 + Mkt.rewardRecipient) reward
  let s := account s 3 0 (0x3333, 1, 2, 3) coreProgram portfolioSize
  let s := account s 5 0 reward (0, 0, 0, 0) 0
  let s := holding s 6 feeKey quoteMint pool 0
  let s := account s 7 0 dexKey coreProgram 0
  let s := holding s 8 payoutKey quoteMint dexKey 0
  let s := account s 9 0 quoteMint tokenProgram 82
  let s := account s 10 0 tokenProgram (0, 0, 0, 0) 0
  let s := account s 11 0 coreProgram (0, 0, 0, 0) 0
  holding s 13 escrowKey quoteMint pool 0

def positions : List UInt64 := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

/-- The data lengths of the accounts at the used positions. -/
def sizes : List (UInt64 × UInt64) :=
  [(0, poolSize), (2, marketSize), (3, portfolioSize), (5, 0), (6, tokenSize), (7, 0), (8, tokenSize), (9, 82), (10, 0), (11, 0)]

/-- Written last, so that the theorem below reads them without unfolding the whole state: the data lengths, the keys of the
    pool and of the four accounts that an order may write, what tells the market, and the amounts. -/
def finals : List (UInt64 × UInt64) :=
  sizes.map (fun w => (base w.1 + 80, w.2)) ++
  [(base 0 + 8, poolWord), (base 2 + 8, 0x2222), (base 3 + 8, 0x3333), (base 6 + 8, 0xffff), (base 8 + 8, 0xeeee),
   (base 2 + 40, CORE_PROGRAM_0), (base 2 + 48, CORE_PROGRAM_1), (base 2 + 56, CORE_PROGRAM_2), (base 2 + 64, CORE_PROGRAM_3),
   (base 2 + 88 + Mkt.marketId, 7), (base 0 + 88 + Pool.marketId, 7),
   (base 2 + 88 + Mkt.dex, DEX_0), (base 2 + 88 + Mkt.dex + 8, DEX_1), (base 2 + 88 + Mkt.dex + 16, DEX_2), (base 2 + 88 + Mkt.dex + 24, DEX_3),
   (base 2 + 88 + Mkt.rewardAccrued, 1003), (base 2 + 88 + Mkt.buffer, 300), (base 0 + 88 + Pool.feeCarry, 6000),
   (base 0 + 88 + Pool.treasuryHeld, 50), (base 0 + 88 + Pool.treasuryAccrued, 70), (base 0 + 88 + Pool.owedQuote, 500),
   (base 6 + 88 + tokenAmount, 60), (base 13 + 88 + tokenAmount, 600), (base 3 + 88 + Pfl.capital, 5000), (base 8 + 88 + tokenAmount, 9000)]

def coreBytes : List UInt8 := [CORE_PROGRAM_0, CORE_PROGRAM_1, CORE_PROGRAM_2, CORE_PROGRAM_3].flatMap CurveChecks.leBytes

/-- A market with this status, which is written with the market's first word before `finals`. Core counts as a linked program: only the
    writes of such a program to token accounts, which Core makes through the Token program, are committed by the runtime model.
    The state records for every account the length in its header. -/
def world (status : UInt8) : SvmState :=
  let s := GraduationProofs.put (((place built 0 positions).writeU32 (base 2 + 88) marketMagic).writeU8 (base 2 + 88 + Mkt.status)
      status) finals
  { s with
    callerProgramId := programBytes, stackSp := 0x200001000, cpiHandler := core, linkedCalleeProgs := [coreBytes],
    callerSlotOrigDataLens := fun y => some (s.readU64 (y + 80)) }

/-- The market is resolved, a reward of 1,003 is accrued with a carry of 6,000, and the buffer holds 300. -/
def settling : SvmState := world 2

#guard built.readU64 (base 0 + 8) == poolWord
#guard sizes.all fun w => built.readU64 (base w.1 + 80) == w.2

/-! ### The premises can be met -/

theorem world_is : settling.stackSp = 0x200001000 ∧ (∀ y, settling.callerSlotOrigDataLens y = some (settling.readU64 (y + 80))) ∧
    ∀ a, settling.mem a = (GraduationProofs.put (((place built 0 positions).writeU32 (base 2 + 88) marketMagic).writeU8 (base 2 + 88 + Mkt.status) 2) finals).mem a := by
  unfold settling world
  exact ⟨rfl, recorded_as (GraduationProofs.put _ finals) _ _ _ _, fun _ => rfl⟩

theorem finals_far (a : UInt64) (h : a.toNat < 0x400000000 ∨ (0x400010058 ≤ a.toNat ∧ a.toNat < 0x40001005d)) (s : SvmState) :
    (GraduationProofs.put s finals).mem a = s.mem a := by
  refine put_mem finals a (fun w m => ?_) s
  have all : ∀ w ∈ finals, w.1.toNat + 8 < 2 ^ 64 ∧ 0x400000000 ≤ w.1.toNat ∧ (w.1.toNat + 8 ≤ 0x400010058 ∨ 0x40001005d ≤ w.1.toNat) := by decide
  have := all w m
  omega

theorem go {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s : SvmState} {a : α} {r : SvmStep β} (h : m s = .ok a s) (k : f a s = r) : (m >>= f) s = r := by
  show SolanaM.bind m f s = r
  unfold SolanaM.bind
  rw [h]
  exact k

theorem key_is {p w0 w1 w2 w3 : UInt64} {s : SvmState} (h0 : s.readU64 p = w0) (h1 : s.readU64 (p + 8) = w1) (h2 : s.readU64 (p + 16) = w2)
    (h3 : s.readU64 (p + 24) = w3) : keyIs p w0 w1 w2 w3 s = .ok true s := by
  unfold keyIs
  refine go (load64_ok.mpr ⟨rfl, rfl⟩) <| go (load64_ok.mpr ⟨rfl, rfl⟩) <| go (load64_ok.mpr ⟨rfl, rfl⟩) <| go (load64_ok.mpr ⟨rfl, rfl⟩) <| pure_ok.mpr ⟨?_, rfl⟩
  rw [UInt64.add_zero, h0, h1, h2, h3]
  simp

/-- A byte written before `finals`, and away from them, is still there. For any state `t`, so that nothing of it is evaluated. -/
theorem last_byte {s : SvmState} (t : SvmState) (a : UInt64) (v : UInt8) (is : s.mem a = (GraduationProofs.put (t.writeU8 a v) finals).mem a)
    (far : a.toNat < 0x400000000 ∨ (0x400010058 ≤ a.toNat ∧ a.toNat < 0x40001005d)) : s.readU8 a = v :=
  is.trans <| (finals_far a far _).trans (mem_writeU8_same t a v)

/-- A market of this instance with status 2 is known as resolved. -/
theorem known_two {market p : UInt64} {s : SvmState} (o0 : s.readU64 (market + 40) = CORE_PROGRAM_0) (o1 : s.readU64 (market + 40 + 8) = CORE_PROGRAM_1)
    (o2 : s.readU64 (market + 40 + 16) = CORE_PROGRAM_2) (o3 : s.readU64 (market + 40 + 24) = CORE_PROGRAM_3) (len : s.readU64 (market + 80) = marketSize)
    (magic : s.readU32 (market + 88) = marketMagic) (d0 : s.readU64 (market + 88 + Mkt.dex) = DEX_0) (d1 : s.readU64 (market + 88 + Mkt.dex + 8) = DEX_1)
    (d2 : s.readU64 (market + 88 + Mkt.dex + 16) = DEX_2) (d3 : s.readU64 (market + 88 + Mkt.dex + 24) = DEX_3)
    (id : s.readU64 (market + 88 + Mkt.marketId) = s.readU64 (p + Pool.marketId)) (two : s.readU8 (market + 88 + Mkt.status) = 2) : statusOf market p s = 2 := by
  have run : knownMarket market p s = .ok 2 s := by
    have status : marketStatus market p s = .ok 2 s := by
      unfold marketStatus
      refine go (key_is o0 o1 o2 o3) <| go (len_ok.mpr ⟨rfl, rfl⟩) ?_
      rw [len]
      refine go (load32_ok.mpr ⟨rfl, rfl⟩) ?_
      rw [UInt64.add_zero, show s.readU32 (AccountView.dataPtr market) = marketMagic from magic]
      refine go (key_is d0 d1 d2 d3) <| go (load64_ok.mpr ⟨rfl, rfl⟩) <| go (load64_ok.mpr ⟨rfl, rfl⟩) ?_
      rw [show s.readU64 (AccountView.dataPtr market + Mkt.marketId) = s.readU64 (p + Pool.marketId) from id, ite_eq_right (by simp)]
      refine go (load8_ok.mpr ⟨rfl, rfl⟩) ?_
      rw [show s.readU8 (AccountView.dataPtr market + Mkt.status) = 2 from two]
      rfl
    exact go status (go (a := ()) (require_ok.mpr ⟨by decide, rfl⟩) rfl)
  unfold statusOf
  rw [run]

/-- What the statements below use of `settling`. They are proved for any such state and one by one, so that a kernel neither unfolds the
    state nor holds all of them at once. -/
structure Settled (s : SvmState) : Prop where
  sp : s.stackSp.toNat = 0x200001000
  record : ∀ y, s.callerSlotOrigDataLens y = some (s.readU64 (y + 80))
  mem : ∀ a, s.mem a =
    (GraduationProofs.put (((place built 0 positions).writeU32 (base 2 + 88) marketMagic).writeU8 (base 2 + 88 + Mkt.status) 2) finals).mem a

theorem settled : Settled settling := ⟨by rw [world_is.1]; rfl, world_is.2.1, world_is.2.2⟩

section
variable {s : SvmState} (h : Settled s)
include h

theorem Settled.at_ {q x : UInt64} (e : GraduationProofs.seen q finals none = some x) (fits : q.toNat + 8 ≤ 2 ^ 64) : s.readU64 q = x :=
  (read64_same fits fun y _ _ => h.mem y).trans (GraduationProofs.word e fits (by decide))

theorem Settled.slot (i : UInt64) (l : i.toNat < positions.length) : s.readU64 (arr + 8 * i) = base positions[i.toNat] := by
  have mem := h.mem
  have a : arr.toNat = 0x300000000 := rfl
  obtain ⟨-, -, inside⟩ := slot_at built 0 positions (by decide)
  have w8 := wrote8 ((place built 0 positions).writeU32 (base 2 + 88) marketMagic) (p := base 2 + 88 + Mkt.status) (v := 2)
  have w32 := wrote32 (place built 0 positions) (p := base 2 + 88) (v := marketMagic) (by decide)
  have b1 : (base 2 + 88 + Mkt.status).toNat = 0x40001005c := rfl
  have b2 : (base 2 + 88).toNat = 0x400010058 := rfl
  have := inside i.toNat l
  rw [Nat.zero_add, UInt64.ofNat_toNat] at this
  refine Eq.trans ?_ this
  have n : positions.length = 12 := rfl
  have e : (arr + 8 * i).toNat = arr.toNat + 8 * i.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_mul]; simp; omega
  exact read64_same (by omega) fun y _ m => (mem y).trans <| (finals_far y (by omega) _).trans <| (w8.mem y (by omega)).trans (w32.mem y (by omega))

theorem Settled.name : ∀ i ∈ used, acct s arr i = base i := by
  intro i m
  simp only [used, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h.slot _ (by decide)

theorem Settled.sized : ∀ i ∈ used, Sized room s (acct s arr i) := fun i m => by
  have all : ∀ i ∈ used, i ∈ sizes.map Prod.fst := by simp [used, sizes]
  rw [h.name i m]
  obtain ⟨w, mw, rfl⟩ := List.mem_map.mp (all i m)
  exact sized_all (l := finals) (sizes := sizes) h.record h.at_ (by decide +kernel) w mw

theorem Settled.status : s.readU8 (base 2 + 88 + Mkt.status) = 2 :=
  last_byte _ _ _ (h.mem _) (by decide)

theorem Settled.magic : s.readU32 (base 2 + 88) = marketMagic := by
  have w8 := wrote8 ((place built 0 positions).writeU32 (base 2 + 88) marketMagic) (p := base 2 + 88 + Mkt.status) (v := 2)
  have b1 : (base 2 + 88 + Mkt.status).toNat = 0x40001005c := rfl
  have b2 : (base 2 + 88).toNat = 0x400010058 := rfl
  exact (read32_same (by decide) fun y _ m => (h.mem y).trans <| (finals_far y (by omega) _).trans (w8.mem y (by omega))).trans (readU32_writeU32_same ..)

theorem Settled.owner : s.readU64 (base 2 + 40) = CORE_PROGRAM_0 ∧ s.readU64 (base 2 + 40 + 8) = CORE_PROGRAM_1 ∧
    s.readU64 (base 2 + 40 + 16) = CORE_PROGRAM_2 ∧ s.readU64 (base 2 + 40 + 24) = CORE_PROGRAM_3 ∧ s.readU64 (base 2 + 80) = marketSize :=
  ⟨h.at_ (by decide) (by decide), h.at_ (by decide) (by decide), h.at_ (by decide) (by decide), h.at_ (by decide) (by decide),
    h.at_ (by decide) (by decide)⟩

theorem Settled.dex : s.readU64 (base 2 + 88 + Mkt.dex) = DEX_0 ∧ s.readU64 (base 2 + 88 + Mkt.dex + 8) = DEX_1 ∧
    s.readU64 (base 2 + 88 + Mkt.dex + 16) = DEX_2 ∧ s.readU64 (base 2 + 88 + Mkt.dex + 24) = DEX_3 :=
  ⟨h.at_ (by decide) (by decide), h.at_ (by decide) (by decide), h.at_ (by decide) (by decide), h.at_ (by decide) (by decide)⟩

theorem Settled.number : s.readU64 (base 2 + 88 + Mkt.marketId) = s.readU64 (base 0 + 88 + Pool.marketId) :=
  (h.at_ (x := 7) (by decide) (by decide)).trans (h.at_ (x := 7) (by decide) (by decide)).symm

theorem Settled.two : statusOf (acct s arr Blk.market) (acct s arr Blk.pool + 88) s = 2 := by
  rw [h.name Blk.pool (by decide), h.name Blk.market (by decide)]
  obtain ⟨o0, o1, o2, o3, len⟩ := h.owner
  obtain ⟨d0, d1, d2, d3⟩ := h.dex
  exact known_two o0 o1 o2 o3 len h.magic d0 d1 d2 d3 h.number h.status

theorem Settled.keys : s.readU64 (base 0 + 8) = poolWord ∧ s.readU64 (base 2 + 8) = 0x2222 ∧ s.readU64 (base 3 + 8) = 0x3333 ∧
    s.readU64 (base 6 + 8) = 0xffff ∧ s.readU64 (base 8 + 8) = 0xeeee :=
  ⟨h.at_ (by decide) (by decide), h.at_ (by decide) (by decide), h.at_ (by decide) (by decide), h.at_ (by decide) (by decide),
    h.at_ (by decide) (by decide)⟩

omit h in
theorem differ {x y v w : UInt64} (hx : s.readU64 (x + 8) = v) (hy : s.readU64 (y + 8) = w) (n : v ≠ w) :
    readPubkey s (x + 8) ≠ readPubkey s (y + 8) :=
  fun e => n (hx.symm.trans ((congrArg (·.w0) e).trans hy))

theorem Settled.distinct (spaced : ∀ i ∈ used, ∀ j ∈ used, Beside room (acct s arr i) (acct s arr j)) : Distinct room s arr := by
  obtain ⟨k0, k2, k3, k6, k8⟩ := h.keys
  have n0 := h.name Blk.pool (by decide); have n2 := h.name Blk.market (by decide); have n3 := h.name Blk.portfolio (by decide)
  have n6 := h.name Blk.feeEscrow (by decide); have n8 := h.name Blk.vault (by decide)
  refine ⟨spaced, ?_, ?_, ?_⟩
  · intro j m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl
    · rw [show s.readU64 _ = _ from n0, show s.readU64 _ = _ from n2]; exact differ k0 k2 (by decide)
    · rw [show s.readU64 _ = _ from n0, show s.readU64 _ = _ from n3]; exact differ k0 k3 (by decide)
    · rw [show s.readU64 _ = _ from n0, show s.readU64 _ = _ from n6]; exact differ k0 k6 (by decide)
    · rw [show s.readU64 _ = _ from n0, show s.readU64 _ = _ from n8]; exact differ k0 k8 (by decide)
  · intro j m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · rw [show s.readU64 _ = _ from n2, show s.readU64 _ = _ from n3]; exact differ k2 k3 (by decide)
    · rw [show s.readU64 _ = _ from n2, show s.readU64 _ = _ from n6]; exact differ k2 k6 (by decide)
    · rw [show s.readU64 _ = _ from n2, show s.readU64 _ = _ from n8]; exact differ k2 k8 (by decide)
  · intro j m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · rw [show s.readU64 _ = _ from n3, show s.readU64 _ = _ from n2]; exact differ k3 k2 (by decide)
    · rw [show s.readU64 _ = _ from n3, show s.readU64 _ = _ from n6]; exact differ k3 k6 (by decide)
    · rw [show s.readU64 _ = _ from n3, show s.readU64 _ = _ from n8]; exact differ k3 k8 (by decide)

theorem Settled.amounts : carryAt s arr = 6000 ∧ rewardOf s arr = 1003 ∧ held s (acct s arr Blk.feeEscrow) = 60 ∧
    s.readU64 (base 0 + 88 + Pool.treasuryHeld) = 50 := by
  refine ⟨?_, ?_, ?_, h.at_ (by decide) (by decide)⟩
  · unfold carryAt; rw [h.name Blk.pool (by decide)]; exact h.at_ (by decide) (by decide)
  · unfold rewardOf; rw [h.name Blk.market (by decide)]; exact h.at_ (by decide) (by decide)
  · rw [h.name Blk.feeEscrow (by decide)]; exact h.at_ (by decide) (by decide)

end

theorem escrow_far : ∀ i ∈ used, Beside room (base i) (base 13) := by
  intro i m
  simp only [used, List.mem_cons, List.not_mem_nil, or_false] at m
  unfold Beside Aside room
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The premises of `settle_orders` and of what follows from it (`Accepted`, except that the run succeeds, which a `#guard`
    below evaluates) hold together in `settling`, and so do those about the carry and the fee escrow. -/
theorem settling_met : Block settling arr ∧ 3104 ≤ settling.stackSp.toNat ∧ acct settling arr Blk.pool = base 0 ∧
    statusOf (acct settling arr Blk.market) (acct settling arr Blk.pool + 88) settling = 2 ∧
    (∀ i ∈ used, Sized room settling (acct settling arr i)) ∧ Distinct room settling arr ∧
    (carryAt settling arr).toNat < 10000 ∧ Account (base 13) ∧ (∀ i ∈ used, Beside room (acct settling arr i) (base 13)) ∧
    base 13 ∉ used.map (acct settling arr) ∧
    (settling.readU64 (base 0 + 88 + Pool.treasuryHeld)).toNat ≤ (held settling (acct settling arr Blk.feeEscrow)).toNat ∧
    (held settling (acct settling arr Blk.feeEscrow)).toNat + (treasuryPart settling arr).toNat < 2 ^ 64 := by
  have h := settled
  generalize settling = s at h ⊢
  have a : arr.toNat = 0x300000000 := rfl
  obtain ⟨inp, spaced⟩ := laid_out h.sp (by decide) (by simp [positions]) h.slot
  obtain ⟨carry, reward, fee, treasury⟩ := h.amounts
  refine ⟨⟨by rw [h.sp, a]; decide, by decide, fun i m => inp.acc i (used_small i m), fun i m j n => inp.apart i j (used_small i m) (used_small j n)⟩,
    by rw [h.sp]; decide, h.name Blk.pool (by decide), h.two, h.sized, h.distinct fun i m j n => spaced i j (used_small i m) (used_small j n),
    by rw [carry]; decide, by unfold Account; decide, fun i m => by rw [h.name i m]; exact escrow_far i m, ?_, ?_, ?_⟩
  · rw [List.map_congr_left h.name]; decide
  · rw [fee, treasury]; decide
  · rw [fee]; unfold treasuryPart; rw [reward, carry]; decide

/-! ### The settlement is accepted, and broken ones contradict the conclusions -/

def settle : SolanaM Unit := settleFees arr (base 0 + 88)
def capitalNow (s : SvmState) : UInt64 := capitalOf s (base 3)

/-- What a settlement that took `buffer` leaves with this stand-in for Core, which also keeps the other pot of the market at
    each payout; the theorems do not say that. With the carry the pool's part of 1,003 is 803. -/
def holds (buffer : UInt64) (s t : SvmState) : Bool :=
  let p := base 0 + 88
  t.readU64 (p + Pool.treasuryHeld) == 250 && t.readU64 (p + Pool.treasuryAccrued) == 270 && t.readU64 (p + Pool.feeCarry) == 0 &&
  t.readU64 (p + Pool.owedQuote) == s.readU64 (p + Pool.owedQuote) && held t (base 13) == held s (base 13) && held t (base 6) == held s (base 6) + 200 &&
  capitalNow t == capitalNow s + 803 + buffer && t.readU64 (base 2 + 88 + Mkt.rewardAccrued) == 0 &&
  t.readU64 (base 2 + 88 + Mkt.buffer) == s.readU64 (base 2 + 88 + Mkt.buffer) - buffer

#guard after (settle settling) (holds 300 settling)

/- In an active market the buffer stays. -/
#guard after (settle (world 0)) (holds 0 (world 0))

/- What a called program writes to accounts that the order does not name as writable is not committed: here to what the
   pool owes to requests and to a token account outside the block. -/
def reaching : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8) :=
  adding fun m inv => (base 0 + 88 + Pool.owedQuote, 1) :: (base 13 + 88 + tokenAmount, 1) :: moves m inv
#guard after (settle { settling with cpiHandler := reaching }) (holds 300 settling)

/- A called program that accepts and moves nothing is refused by the look at the balances. -/
#guard refused (settle { settling with cpiHandler := fun m _ => (0, m) })

/-- Broken: the reward is split, and the treasury's part is not booked. -/
def settleForgets (block p : UInt64) : SolanaM Unit := do
  let before ← loadU64 p Pool.treasuryHeld
  settleFees block p
  storeU64 p Pool.treasuryHeld before
#guard after (settleForgets arr (base 0 + 88) settling) fun t => !holds 300 settling t

end PerpUpG0004.LpFeeChecks
