/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Checks on the theorems of LpExecuted.lean and LpRedeemValue.lean: their premises about the entry hold together in a concrete
  state (`redeem_met`), and an execution is accepted from it. LpRedeemRuns.lean has the variants. The stand-in
  below moves balances as the orders name them; it does nothing else that the Token program or Core do. The `#guard` lines execute
  the compiled Lean of `executePriced`: that the run succeeds is a test by evaluation, not a proof.
-/
import PerpUpG0004.LpFeeChecks
import PerpUpG0004.LpRedeemValue

set_option autoImplicit false
set_option maxRecDepth 8000

namespace PerpUpG0004.LpRedeemChecks

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper PerpUpG0004.LpExecuted
open PerpUpG0004.LpRedeemSteps (Party)
open PerpUpG0004.LpCollected (role held Covered unpaid)
open PerpUpG0004.LpCohortSettled (supplyOf)
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Sized Lengths Beside Spaced)
open PerpUpG0004.CurveChecks
  (Words arr prog base putKey account holding tokenProgram quoteMint programId programBytes userKey holdingKey escrowKey payoutKey
  feeKey mintKey payerKey derived word room sized_all recorded_as put_mem after refused)
open PerpUpG0004.LpCollectChecks (bump poolAddress hashed poolWord)
open PerpUpG0004.LpFeeChecks (moves adding coreProgram dexKey coreBytes)

/-! ### A stand-in for the Token program and Core -/

/-- The words added: a burn (8) and a transfer (12) of the Token program, Core's withdrawal (7), and a refresh (10), which changes
    nothing. The other orders are those of the fee settlement. -/
def acts (m : UInt64 → UInt8) (inv : CpiInvocation) : List (UInt64 × UInt64) :=
  let at' (i : UInt64) := word m (inv.metasPtr + 16 * i) - 8 + 88
  let op := m inv.dataPtr
  let amount := word m (inv.dataPtr + 1)
  if op == 8 then [(at' 0 + tokenAmount, 0 - amount), (at' 1 + mintSupply, 0 - amount)]
  else if op == 12 then [(at' 0 + tokenAmount, 0 - amount), (at' 2 + tokenAmount, amount)]
  else if op == 7 then [(at' 1 + Pfl.capital, 0 - amount), (at' 3 + tokenAmount, amount), (at' 5 + tokenAmount, 0 - amount)]
  else if op == 10 then []
  else moves m inv

def programs : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8) := adding acts

/-! ### The state. Account `i` of the instruction is `base i`; the release escrow, which is none of them, is `base 21`. -/

def way : UInt64 := 0x2ffffe000
def clock : UInt64 := 0x2ffffe800
def vaultKey : Words := (VAULT_0, VAULT_1, VAULT_2, VAULT_3)
def shareKey : Words := (0x7777, 1, 2, 3)
def marketKey : Words := (0x2222, 1, 2, 3)

def rewardAddress : SolanaM Words := do
  let s ← stackAlloc recordBlock
  seedStart s rewardTag bump (base 1 + 8)
  hashed s 2

/-- The accounts of the execution, before the words of `finals`. The market has the first place of the portfolio. -/
def built : SvmState :=
  let s : SvmState := { mem := fun _ => 0, cpiHandler := programs }
  let s := putKey s prog programId
  let p := base 1 + 88
  let s := account s 0 1 payerKey (0, 0, 0, 0) 0
  let s := account s 1 0 (0, 0, 0, 0) programId poolSize
  let s := ((s.writeU64 p poolMagic).writeU8 (p + Pool.bump) bump).writeU8 (p + Pool.rewardBump) bump
  -- the key of the coin stands in for that of the curve
  let s := putKey (putKey (putKey s (p + Pool.mint) mintKey) (p + Pool.curve) mintKey) (p + Pool.releaseEscrow) escrowKey
  let pool := derived (poolAddress p) s
  let s := putKey s (base 1 + 8) pool
  let reward := derived rewardAddress s
  let s := account s 2 0 shareKey tokenProgram 82
  let s := account s 3 0 marketKey coreProgram marketSize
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
  let s := account s 14 0 (0x6666, 1, 2, 3) programId requestSize
  let s := account s 15 0 userKey (0, 0, 0, 0) 0
  let s := holding s 16 payoutKey quoteMint userKey 0
  let s := holding s 17 holdingKey shareKey userKey 5
  let s := holding s 18 (0x1818, 1, 2, 3) quoteMint pool 0
  let s := holding s 19 (0x1919, 1, 2, 3) shareKey pool 0
  let s := account s 20 0 (0x2020, 1, 2, 3) programId lotSize
  let s := holding s 21 escrowKey quoteMint pool 0
  let s := (putKey s (base 4 + 88 + Pfl.legs + Leg.market) marketKey).writeU8 (base 4 + 88 + Pfl.legs + Leg.side) 1
  let s := (s.writeU64 (base 14 + 88) requestMagic).writeU64 (base 20 + 88) lotMagic
  (s.writeU64 clock 1001).writeU64 (clock + 32) 2010

def all21 : List UInt64 := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]

/-- The accounts whose keys the premises compare, and the first words of these keys. -/
def compared : List UInt64 := [1, 2, 3, 4, 7, 9, 14, 16, 18, 19, 20]
def first (i : UInt64) : UInt64 :=
  if i = 1 then poolWord else if i = 2 then 0x7777 else if i = 3 then 0x2222 else if i = 4 then 0x3333 else if i = 7 then 0xffff
  else if i = 9 then VAULT_0 else if i = 14 then 0x6666 else if i = 16 then 0xeeee else if i = 18 then 0x1818 else if i =
    19 then 0x1919 else 0x2020

/-- The data length of every account at the entry. -/
def sizes : List (UInt64 × UInt64) :=
  [(0, 0), (1, poolSize), (2, 82), (3, marketSize), (4, portfolioSize), (5, priceSize), (6, 0), (7, tokenSize), (8, 0),
    (9, tokenSize), (10, 82), (11, 0), (12, 0), (13, referenceSize), (14, requestSize), (15, 0), (16, tokenSize), (17, tokenSize),
    (18, tokenSize), (19, tokenSize), (20, lotSize)]

/-- Written last, so that the theorem below reads them without unfolding the whole state: the list of the accounts, their data
    lengths, the keys that must differ, the words at `way`, and the amounts. -/
def finals : List (UInt64 × UInt64) :=
  all21.map (fun i => (arr + 8 * i, base i)) ++
  sizes.map (fun w => (base w.1 + 80, w.2)) ++
  compared.map (fun i => (base i + 8, first i)) ++
  [(way + Way.token, base 11), (way + Way.pool, base 1), (way + Way.owner, base 15), (way + Way.request, base 14), (way + Way.lot,
    base 20),
   (base 3 + 88 + Mkt.marketId, 7), (base 1 + 88 + Pool.marketId, 7),
   (base 3 + 88 + Mkt.dex, DEX_0), (base 3 + 88 + Mkt.dex + 8, DEX_1), (base 3 + 88 + Mkt.dex + 16, DEX_2),
     (base 3 + 88 + Mkt.dex + 24, DEX_3),
   (base 3 + 88 + Mkt.rewardAccrued, 1003), (base 3 + 88 + Mkt.buffer, 0), (base 3 + 88 + Mkt.markPrice, 77),
     (base 5 + 88 + Price.price, 77),
   (base 5 + 88 + Price.postedSlot, 1000), (base 5 + 88 + Price.publishTime, 2000), (base 5 + 88 + Price.signedSlot, 1000),
     (base 13 + 88 + Ref.time, 2000),
   (base 1 + 88 + Pool.feeCarry, 6000), (base 1 + 88 + Pool.treasuryHeld, 50), (base 1 + 88 + Pool.settledUnpaid, 500),
     (base 1 + 88 + Pool.lockedShares, 100),
   (base 1 + 88 + Pool.lockEpoch, 7), (base 1 + 88 + Pool.pendingRedeemShares, 300), (base 1 + 88 + Pool.pendingDepositQuote, 540),
     (base 1 + 88 + Pool.owedQuote, 60),
   (base 2 + 88 + mintSupply, 900), (base 4 + 88 + Pfl.capital, 5000), (base 4 + 88 + Pfl.lockedMm, 57), (base 4 + 88 + Pfl.im, 0),
   (base 4 + 88 + Pfl.legs + Leg.profit, 20),
   (base 14 + 88 + Req.amount, 200), (base 14 + 88 + Req.minOut, 100), (base 14 + 88 + Req.maxForfeit, 4),
   (base 7 + 88 + tokenAmount, 60), (base 9 + 88 + tokenAmount, 9000), (base 16 + 88 + tokenAmount, 40),
     (base 18 + 88 + tokenAmount, 600),
   (base 19 + 88 + tokenAmount, 700), (base 21 + 88 + tokenAmount, 600)]

/-- An active market in which the pool has a position, and a pending request to redeem that may lock shares. -/
def patched (leg : UInt8) : SvmState :=
  ((((((built.writeU32 (base 3 + 88) marketMagic).writeU8 (base 3 + 88 + Mkt.status) 0).writeU8
    (base 4 + 88 + Pfl.legs + Leg.active) leg).writeU8
    (base 14 + 88 + Req.kind) 1).writeU8 (base 14 + 88 + Req.flags) 0).writeU8 (base 14 + 88 + Req.state) 0)

/-- A market with this byte as the first of the pool's position in it. The state records for every account the length in its
    header. -/
def world (leg : UInt8) : SvmState :=
  let s := GraduationProofs.put (patched leg) finals
  { s with
    callerProgramId := programBytes, stackSp := 0x200004000, cpiHandler := programs, linkedCalleeProgs := [coreBytes],
    callerSlotOrigDataLens := fun y => some (s.readU64 (y + 80)) }

/-- The pool has a position. -/
def redeemWorld : SvmState := world 1

#guard built.readU64 (base 1 + 8) == poolWord
#guard (let q := base 1 + 88 + Pool.releaseEscrow
  (built.readU64 q, built.readU64 (q + 8), built.readU64 (q + 16), built.readU64 (q + 24)) == escrowKey) -- the pool names it
#guard sizes.all fun w => built.readU64 (base w.1 + 80) == w.2
#guard compared.all fun i => built.readU64 (base i + 8) == first i

/-! ### The runs -/

def execute (s : SvmState) : SvmStep Unit := executePriced arr way (base 14 + 88) clock s
def field (s : SvmState) (o : UInt64) : UInt64 := s.readU64 (base 1 + 88 + o)

/-- What a redemption of 200 shares leaves that pays `pay` from the capital `free` and with the fee escrow at `fees` after the fee
    settlement, locks `lock` shares, and leaves `owed` in the deposit escrow. -/
def holds (free fees pay lock owed : UInt64) (t : SvmState) : Bool :=
  t.readU64 (base 2 + 88 + mintSupply) == 700 && t.readU64 (base 4 + 88 + Pfl.capital) == free - pay && held t
    (base 19) == 500 && held t (base 17) == 5 &&
  held t (base 16) == 40 + (pay - owed) && held t (base 18) == 600 + owed && held t (base 21) == 600 && held t (base 7) == fees &&
  field t Pool.lockedShares == 100 + lock && field t Pool.lockEpoch == 7 && field t Pool.pendingRedeemShares == 100 &&
  field t Pool.pendingDepositQuote == 540 &&
  field t Pool.owedQuote == 60 + owed && field t Pool.owedShares == 0 && field t Pool.settledUnpaid == 500

/-- The request is closed, or the receipt of `owed`. -/
def ended (owed : UInt64) (t : SvmState) : Bool :=
  if owed == 0 then t.readU64 (base 14 + 88) == 0 && t.readU64 (base 14 + 80) == 0
  else t.readU8 (base 14 + 88 + Req.state) == 3 && t.readU64 (base 14 + 88 + Req.owedQuote) == owed

/- Five orders: Core's refresh, the claim of the reward of 1,003 and the deposit of the pool's 803 of it, the burn and the
   withdrawal. All 200 shares are paid: a fifth of the capital of 5,803 and the locked margin of 57, which is 1,172. They give up
   4 of the pending profit of 20, as much as the request allows. LpRedeemRuns.lean has the other outcomes. -/
#guard after (execute redeemWorld) fun t => holds 5803 260 1172 0 0 t && ended 0 t && t.readU64 (base 20 + 88) == 0

/-! ### The premises can be met -/

theorem world_is : redeemWorld.stackSp = 0x200004000 ∧ (∀ y, redeemWorld.callerSlotOrigDataLens y = some (redeemWorld.readU64
    (y + 80))) ∧
    ∀ a, redeemWorld.mem a = (GraduationProofs.put (patched 1) finals).mem a := by
  unfold redeemWorld world
  exact ⟨rfl, recorded_as (GraduationProofs.put (patched 1) finals) _ _ _ _, fun _ => rfl⟩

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

/-- The three bytes of the request, which `finals` leaves. -/
theorem world_bytes : redeemWorld.readU8 (base 14 + 88 + Req.kind) = 1 ∧ redeemWorld.readU8 (base 14 + 88 + Req.state) = 0 := by
  obtain ⟨-, -, mem⟩ := world_is
  have far (a : UInt64) (h : a = base 14 + 88 + Req.kind ∨ a = base 14 + 88 + Req.state) :
    (GraduationProofs.put (patched 1) finals).mem a = (patched 1).mem a := by
    refine put_mem finals a (fun w m => ?_) _
    have all : ∀ w ∈ finals, w.1.toNat + 8 < 2 ^ 64 ∧ (w.1.toNat + 8 ≤ (base 14 + 88 + Req.kind).toNat ∨
      (base 14 + 88 + Req.state).toNat < w.1.toNat) := by decide +kernel
    have q := all w m
    have b : (base 14 + 88 + Req.kind).toNat + 2 = (base 14 + 88 + Req.state).toNat := by decide
    rcases h with rfl | rfl <;> omega
  have k := (mem (base 14 + 88 + Req.kind)).trans (far _ (.inl rfl))
  have st := (mem (base 14 + 88 + Req.state)).trans (far _ (.inr rfl))
  refine ⟨k.trans ?_, st.trans ?_⟩
  · unfold patched
    generalize ((built.writeU32 (base 3 + 88) marketMagic).writeU8 (base 3 + 88 + Mkt.status) 0).writeU8
      (base 4 + 88 + Pfl.legs + Leg.active) 1 = x
    rfl
  · unfold patched
    generalize ((built.writeU32 (base 3 + 88) marketMagic).writeU8 (base 3 + 88 + Mkt.status) 0).writeU8
      (base 4 + 88 + Pfl.legs + Leg.active) 1 = x
    rfl

/-- What the theorem below reads in the state. -/
theorem world_reads : (∀ i ∈ all21, role redeemWorld arr i = base i) ∧ (∀ i ∈ compared, redeemWorld.readU64 (base i + 8) =
    first i) ∧
    (unpaid redeemWorld (base 1) = 500 ∧ held redeemWorld (base 21) = 600 ∧ redeemWorld.readU64 (base 14 + 88 + Req.amount) = 200 ∧
      redeemWorld.readU64 (base 2 + 88 + mintSupply) = 900) ∧
    (redeemWorld.readU64 way = base 11 ∧ redeemWorld.readU64 (way + Way.pool) = base 1 ∧ redeemWorld.readU64 (way + Way.owner) =
      base 15 ∧
      redeemWorld.readU64 (way + Way.request) = base 14 ∧ redeemWorld.readU64 (way + Way.lot) = base 20) ∧
    ∀ i ∈ all21, Sized room redeemWorld (base i) := by
  obtain ⟨-, record, mem⟩ := world_is
  generalize redeemWorld = s at record mem ⊢
  have small : ∀ w ∈ finals, w.1.toNat + 8 < 2 ^ 64 := by decide +kernel
  have at' {q x : UInt64} (e : GraduationProofs.seen q finals none = some x) (fits : q.toNat + 8 ≤ 2 ^ 64) : s.readU64 q = x :=
    (read64_same fits fun y _ _ => mem y).trans (GraduationProofs.word e fits small)
  have slots : ∀ i ∈ all21, role s arr i = base i := by
    intro i m
    simp only [all21, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;>
      exact at' (by decide) (by decide)
  have names : ∀ i ∈ compared, s.readU64 (base i + 8) = first i := by
    intro i m
    simp only [compared, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact at' (by decide) (by decide)
  refine ⟨slots, names, ⟨at' (by decide +kernel) (by decide), at' (by decide +kernel) (by decide), at' (by decide +kernel) (by
    decide), at' (by decide +kernel) (by decide)⟩,
    ⟨at' (by decide +kernel) (by decide), at' (by decide +kernel) (by decide), at' (by decide +kernel) (by decide),
      at' (by decide +kernel) (by decide),
      at' (by decide +kernel) (by decide)⟩, fun i m => ?_⟩
  have all : ∀ i ∈ all21, i ∈ sizes.map Prod.fst := by simp [all21, sizes]
  obtain ⟨w, mw, rfl⟩ := List.mem_map.mp (all i m)
  exact sized_all (l := finals) (sizes := sizes) record at' (by decide +kernel) w mw

/-- The premises of `execution_orders` and of what follows from it (`LpRedeemValue.Accepted`, except that the run succeeds, which
    a `#guard` above evaluates) hold together in `redeemWorld`, and so do the one about the supply and those about the release
    escrow. -/
theorem redeem_met : Start room redeemWorld arr way ∧ Payee redeemWorld arr 16 ∧ Payee redeemWorld arr 18 ∧
    sharesOf redeemWorld arr ≤ supplyOf redeemWorld (role redeemWorld arr) ∧ Account (base 21) ∧
    (∀ i : UInt64, i.toNat < 21 → Beside room (role redeemWorld arr i) (base 21) ∧ base 21 ≠ role redeemWorld arr i) ∧
    Covered redeemWorld (role redeemWorld arr 1) (base 21) := by
  obtain ⟨sp', -, -⟩ := world_is
  obtain ⟨slots, names, words, ways, sized⟩ := world_reads
  obtain ⟨kind, pending⟩ := world_bytes
  generalize redeemWorld = s at sp' slots names words ways sized kind pending ⊢
  have sp : s.stackSp.toNat = 0x200004000 := by rw [sp']; rfl
  have mem (i : UInt64) (l : i.toNat < 21) : i ∈ all21 := by
    have all : ∀ k < 21, UInt64.ofNat k ∈ all21 := by decide
    have m := all i.toNat l
    rwa [UInt64.ofNat_toNat] at m
  have slot (i : UInt64) (l : i.toNat < 21) : role s arr i = base i := slots i (mem i l)
  have acc (i : UInt64) (l : i.toNat < 32) : Account (base i) := by
    have e := base_at i l
    have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
    exact ⟨by omega, by omega⟩
  have spaced : Spaced room s arr 21 := fun i j li lj => by
    rw [show s.readU64 _ = _ from slot i li, show s.readU64 _ = _ from slot j lj]; exact apart i j (by omega) (by omega)
  have key {x : UInt64} {js : List UInt64} (lx : x.toNat < 21) (mx : x ∈ compared) (all : js.all (fun j => decide (j.toNat < 21 ∧
    j ∈ compared ∧ first x ≠ first j)) = true) :
      KeyApart s arr x js := by
    intro j m same
    obtain ⟨lj, mj, ne⟩ := of_decide_eq_true (List.all_eq_true.mp all j m)
    rw [show s.readU64 _ = _ from slot x lx, show s.readU64 _ = _ from slot j lj] at same
    exact ne ((names x mx).symm.trans ((congrArg (·.w0) same).trans (names j mj)))
  refine ⟨⟨⟨by rw [sp]; decide, by decide, fun i l => by rw [show s.readU64 _ = _ from slot i l]; exact acc i (by omega),
        fun i j li lj => (spaced i j li lj).1⟩,
      ⟨by rw [sp]; decide, by decide, ?_, ?_, ?_, ?_, ?_⟩, by rw [sp]; decide,
      ⟨fun i l => by rw [show s.readU64 _ = _ from slot i l]; exact sized i (mem i l), spaced,
        key (by decide) (by decide) (by decide), key (by decide) (by decide) (by decide),
        key (by decide) (by decide) (by decide), key (by decide) (by decide) (by decide), key (by decide) (by decide) (by decide),
          key (by decide) (by decide) (by decide)⟩, ?_, ?_, fun _ => ?_⟩,
    key (by decide) (by decide) (by decide), key (by decide) (by decide) (by decide), ?_, acc 21 (by decide), fun i li => ?_, ?_⟩
  · rw [slot 11 (by decide)]; exact ways.1
  · rw [slot 1 (by decide)]; exact ways.2.1
  · rw [slot 15 (by decide)]; exact ways.2.2.1
  · rw [slot 14 (by decide)]; exact ways.2.2.2.1
  · rw [slot 20 (by decide)]; exact ways.2.2.2.2
  · rw [slot 14 (by decide), kind]; decide
  · rw [slot 14 (by decide)]; exact pending
  · rw [slot 20 (by decide), slot 14 (by decide)]; decide
  · unfold sharesOf supplyOf
    rw [slot 14 (by decide), slot 2 (by decide), words.2.2.1, words.2.2.2]; decide
  · rw [slot i li]
    refine ⟨apart i 21 (by omega) (by decide), fun e => ?_⟩
    have := congrArg UInt64.toNat e
    rw [base_at 21 (by decide), base_at i (by omega)] at this
    simp at this; omega
  · unfold Covered
    rw [slot 1 (by decide), words.1, words.2.1]; decide

end PerpUpG0004.LpRedeemChecks
