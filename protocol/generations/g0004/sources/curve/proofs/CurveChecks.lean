/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Checks on the headline theorems of CurveHandlers.lean: their hypotheses can be met, the instructions succeed from a
  state that meets them, and a broken version of an instruction contradicts the conclusion.

  The state is built here: one pool, its accounts, and a stand-in for the Token program that moves balances. The theorems
  `selling_met`, `buying_met`, `resetting_met` and `sweeping_met` prove the hypotheses for the very states that the
  `#guard` lines start from. The `#guard` lines execute the compiled Lean of the instructions on them; that these runs
  succeed is a test by evaluation, not a proof. The stand-in is not the Token program.
-/
import PerpUpG0004.CurveHandlers
import PerpUpG0004.GraduationProofs

set_option maxRecDepth 4000

namespace PerpUpG0004.CurveChecks

open LeanSVM LeanSVM.CPI LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.DslArith PerpUpG0004.Curve PerpUpG0004.CurveHandlers PerpUpG0003.Steps PerpUpG0003.Payment
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Sized Lengths Spaced)

/-! ### Where things are -/

def arr : UInt64 := 0x300000000
def data : UInt64 := 0x300001000
def prog : UInt64 := 0x300002000
def scratch : UInt64 := 0x300003000

/-- The account of role `i`: 0 user, 1 curve, 2 share mint, 3 the user's shares, 4 quote mint, 5 escrow, 6 the user's
    quote, 7 fee escrow, 8 Token program, 9 config, 10 treasury, 11 rent payer. -/
def base (i : UInt64) : UInt64 := 0x400000000 + 0x8000 * i

abbrev Words := UInt64 × UInt64 × UInt64 × UInt64

def putKey (s : SvmState) (p : UInt64) (k : Words) : SvmState :=
  (((s.writeU64 p k.1).writeU64 (p + 8) k.2.1).writeU64 (p + 16) k.2.2.1).writeU64 (p + 24) k.2.2.2

def putWords (s : SvmState) : List (UInt64 × UInt64) → SvmState
  | [] => s
  | (p, v) :: r => putWords (s.writeU64 p v) r

/-- A serialized account: signer and writable flags, address, owner, data length. -/
def account (s : SvmState) (i : UInt64) (signer : UInt8) (key owner : Words) (length : UInt64) : SvmState :=
  let b := base i
  let s := ((s.writeU8 b 0xff).writeU8 (b + 1) signer).writeU8 (b + 2) 1
  let s := putKey (putKey (s.writeU32 (b + 4) length.toUInt32) (b + 8) key) (b + 40) owner
  (s.writeU64 (b + 72) 1000000000).writeU64 (b + 80) length

def tokenProgram : Words := (TOKEN_PROGRAM_0, TOKEN_PROGRAM_1, TOKEN_PROGRAM_2, TOKEN_PROGRAM_3)
def quoteMint : Words := (QUOTE_MINT_0, QUOTE_MINT_1, QUOTE_MINT_2, QUOTE_MINT_3)
def register : Words := (REGISTER_PROGRAM_0, REGISTER_PROGRAM_1, REGISTER_PROGRAM_2, REGISTER_PROGRAM_3)
def treasury : Words := (TREASURY_OWNER_0, TREASURY_OWNER_1, TREASURY_OWNER_2, TREASURY_OWNER_3)
def programId : Words := (0x1111, 0x2222, 0x3333, 0x4444)
def userKey : Words := (0xaaaa, 1, 2, 3)
def sharesKey : Words := (0xbbbb, 1, 2, 3)
def holdingKey : Words := (0xcccc, 1, 2, 3)
def escrowKey : Words := (0xdddd, 1, 2, 3)
def payoutKey : Words := (0xeeee, 1, 2, 3)
def feeKey : Words := (0xffff, 1, 2, 3)
def treasuryKey : Words := (0x1234, 1, 2, 3)
def payerKey : Words := (0x5678, 1, 2, 3)
def mintKey : Words := (0x9999, 1, 2, 3)
def offerKey : Words := (0x9a9b, 4, 5, 6)

/-- A token account of `mint` held by `owner` with `amount`. -/
def holding (s : SvmState) (i : UInt64) (key mint owner : Words) (amount : UInt64) : SvmState :=
  let d := base i + 88
  let s := account s i 0 key tokenProgram tokenSize
  ((putKey (putKey s d mint) (d + Tok.owner) owner).writeU64 (d + Tok.amount) amount).writeU8 (d + Tok.state) 1

/-- What differs between the runs. -/
structure Numbers where
  phase : UInt8 := 0
  reserve : UInt64 := 100000000
  supply : UInt64 := 100000000000
  escrow : UInt64 := 100000000
  fees : UInt64 := 0
  buffer : UInt64 := 0
  pot : UInt64 := 0
  poolPart : UInt64 := 0
  protocol : UInt64 := 0
  ownerless : UInt64 := 0
  overtaken : UInt8 := 0
  frozenAt : UInt64 := 0
  now : UInt64 := 2000

def target : UInt64 := 1000000000

def curveBump : UInt8 := 254
def configBump : UInt8 := 254

/-- The address the program derives for the pool, computed as `indexedDiff` computes it. -/
def curveAddress (offer : UInt64) : SolanaM Words := do
  let s ← stackAlloc 168
  addressTail s curveTag curveBump
  storeU16 s 8 0
  part (s + 40) 0 s 4
  part (s + 40) 1 offer 32
  part (s + 40) 2 (s + 8) 2
  part (s + 40) 3 (s + 4) 1
  part (s + 40) 4 prog 32
  part (s + 40) 5 (s + 16) 21
  let _ ← sysSha256 (s + 40) 6 (s + 136)
  return (← loadU64 (s + 136) 0, ← loadU64 (s + 136) 8, ← loadU64 (s + 136) 16, ← loadU64 (s + 136) 24)

def configAddress (owner : UInt64) : SolanaM Words := do
  let s ← stackAlloc 136
  addressTail s configTag configBump
  part (s + 40) 0 s 5
  part (s + 40) 1 owner 32
  part (s + 40) 2 (s + 16) 21
  let _ ← sysSha256 (s + 40) 3 (s + 104)
  return (← loadU64 (s + 104) 0, ← loadU64 (s + 104) 8, ← loadU64 (s + 104) 16, ← loadU64 (s + 104) 24)

def derived (m : SolanaM Words) (s : SvmState) : Words :=
  match m s with
  | .ok w _ => w
  | .err _ _ => (0, 0, 0, 0)

def leBytes (w : UInt64) : List UInt8 := (List.range 8).map fun i => (w >>> (8 * UInt64.ofNat i)).toUInt8

/-! ### A stand-in for the Token program -/

/-- The only words it writes: the supply of the share mint and the amounts of four token accounts and the treasury. -/
def fields : List UInt64 := [0x40001007c, 0x400018098, 0x400028098, 0x400030098, 0x400038098, 0x400050098]

def word (m : UInt64 → UInt8) (p : UInt64) : UInt64 := ({ mem := m } : SvmState).readU64 p

/-- The new value of the word at `f`: TransferChecked (12), Burn (8) and MintTo (7) move balances. -/
def moved (m : UInt64 → UInt8) (inv : CpiInvocation) (f : UInt64) : UInt64 :=
  let op := m inv.dataPtr
  let amount := word m (inv.dataPtr + 1)
  let first := word m inv.metasPtr - 8
  let second := word m (inv.metasPtr + 16) - 8
  let third := word m (inv.metasPtr + 32) - 8
  let old := word m f
  if op == 12 then if f == first + 152 then old - amount else if f == third + 152 then old + amount else old
  else if op == 8 then if f == first + 152 || f == second + 124 then old - amount else old
  else if op == 7 then if f == first + 124 || f == second + 152 then old + amount else old
  else old

def over (m : UInt64 → UInt8) (inv : CpiInvocation) (a : UInt64) : List UInt64 → UInt8
  | [] => m a
  | f :: r => if f ≤ a ∧ a < f + 8 then (moved m inv f >>> (8 * (a - f))).toUInt8 else over m inv a r

/-- The bytes of data that every account of this world has room for: more than 10240 above the length of each. -/
def room (_ : UInt64) : Nat := 20480

def token (m : UInt64 → UInt8) (inv : CpiInvocation) : UInt64 × (UInt64 → UInt8) := (0, fun a => over m inv a fields)

/-! ### The state -/

/-- The accounts of one pool. -/
def pool (n : Numbers) : SvmState :=
  let s : SvmState := { mem := fun _ => 0, unixTimestamp := n.now, cpiHandler := token }
  let s := putKey s prog programId
  let s := account s 0 1 userKey (0, 0, 0, 0) 0
  -- the curve record
  let c := base 1 + 88
  let s := account s 1 0 (0, 0, 0, 0) programId curveSize
  let s := putWords s [(c, curveMagic), (c + Crv.target, target), (c + Crv.virtualQuote, 19 * target + n.reserve),
    (c + Crv.virtualShares, 4000 * target - n.supply), (c + Crv.reserve, n.reserve), (c + Crv.feeBps, 100),
    (c + Crv.buffer, n.buffer), (c + Crv.frozenAt, n.frozenAt),
    (c + Crv.pot, n.pot), (c + Crv.poolPart, n.poolPart), (c + Crv.protocol, n.protocol), (c + Crv.ownerlessHeld, n.ownerless)]
  let s := ((s.writeU8 (c + Crv.phase) n.phase).writeU8 (c + Crv.overtaken) n.overtaken).writeU8 (c + Crv.bump) curveBump
  let s := putKey (putKey (putKey s (c + Crv.mint) mintKey) (c + Crv.shareMint) sharesKey) (c + Crv.escrow) escrowKey
  let s := putKey (putKey (putKey s (c + Crv.feeEscrow) feeKey) (c + Crv.payer) payerKey) (c + Crv.offer) offerKey
  let s := putKey s (base 1 + 8) (derived (curveAddress (c + Crv.offer)) s)
  let curve := derived (curveAddress (c + Crv.offer)) s
  let s := (account s 2 0 sharesKey tokenProgram mintSize).writeU64 (base 2 + 88 + Mint.supply) n.supply
  let s := holding s 3 holdingKey sharesKey userKey n.supply
  let s := account s 4 0 quoteMint tokenProgram mintSize
  let s := holding s 5 escrowKey quoteMint curve n.escrow
  let s := holding s 6 payoutKey quoteMint userKey 1000000000
  let s := holding s 7 feeKey quoteMint curve n.fees
  let s := account s 8 0 tokenProgram (0, 0, 0, 0) 0
  -- the config record of the register
  let g := base 9 + 88
  let s := account s 9 0 (0, 0, 0, 0) register configSize
  let s := (s.writeU64 g configMagic).writeU8 (g + Cfg.bump) configBump
  let s := putKey s (base 9 + 8) (derived (configAddress (base 9 + 40)) s)
  let s := holding s 10 treasuryKey quoteMint treasury 0
  account s 11 0 payerKey (0, 0, 0, 0) 0

/-- The account array of an instruction: the accounts of the roles `roles`, one per position. -/
def place (s : SvmState) : Nat → List UInt64 → SvmState
  | _, [] => s
  | i, r :: rest => place (s.writeU64 (arr + 8 * UInt64.ofNat i) (base r)) (i + 1) rest

def programBytes : List UInt8 := [programId.1, programId.2.1, programId.2.2.1, programId.2.2.2].flatMap leBytes

/-- The first word of the address of the pool, as `curveAddress` computes it. -/
def curveWord : UInt64 := 12868596507123725047

/-- The data length of the account of every role. -/
def sizes : List (UInt64 × UInt64) :=
  [(0, 0), (1, curveSize), (2, mintSize), (3, tokenSize), (4, mintSize), (5, tokenSize), (6, tokenSize), (7, tokenSize), (8, 0),
   (9, configSize), (10, tokenSize), (11, 0)]

/-- The first words of the addresses of the pool and of the accounts that the calls may write, and the data lengths. -/
def finals : List (UInt64 × UInt64) :=
  sizes.map (fun w => (base w.1 + 80, w.2)) ++
  [(base 1 + 8, curveWord), (base 2 + 8, 0xbbbb), (base 3 + 8, 0xcccc), (base 5 + 8, 0xdddd), (base 6 + 8, 0xeeee),
   (base 7 + 8, 0xffff), (base 10 + 8, 0x1234)]

def patched (phase : UInt8) (s : SvmState) : SvmState := GraduationProofs.put (s.writeU8 (base 1 + 88 + Crv.phase) phase) finals

theorem put_mem (l : List (UInt64 × UInt64)) (a : UInt64) (h : ∀ w ∈ l, w.1.toNat + 8 < 2 ^ 64 ∧ (a.toNat < w.1.toNat ∨ w.1.toNat + 8 ≤ a.toNat)) :
    ∀ s : SvmState, (GraduationProofs.put s l).mem a = s.mem a := by
  induction l with
  | nil => exact fun _ => rfl
  | cons w rest ih =>
    intro s
    have here := h w List.mem_cons_self
    exact (ih (fun v m => h v (List.mem_cons_of_mem _ m)) _).trans ((wrote64 s here.1).mem a here.2)

theorem patched_low (phase : UInt8) (s : SvmState) (y : UInt64) (l : y.toNat < 0x400000000) : (patched phase s).mem y = s.mem y := by
  refine (put_mem finals y (fun w m => ?_) _).trans ?_
  · have all : ∀ w ∈ finals, w.1.toNat + 8 < 2 ^ 64 ∧ 0x400000000 ≤ w.1.toNat := by decide
    exact ⟨(all w m).1, Or.inl (Nat.lt_of_lt_of_le l (all w m).2)⟩
  · have at' : (base 1 + 88 + Crv.phase).toNat = 0x400008060 := rfl
    exact (wrote8 s (p := base 1 + 88 + Crv.phase) (v := phase)).mem y (by omega)

theorem patched_phase (phase : UInt8) (s : SvmState) : (patched phase s).readU8 (base 1 + 88 + Crv.phase) = phase := by
  refine (put_mem finals (base 1 + 88 + Crv.phase) (by decide) _).trans ?_
  simp [SvmState.writeU8]

/-- The state an instruction starts in. The phase of the pool, the first words of the addresses and the data lengths are written
    once more at the end, so that the theorems below read them without unfolding the whole state. Two `#guard`s below show
    that the pool's word is the computed one and that the lengths are those of the accounts. The state records for every
    account the length in its header. -/
def world (n : Numbers) (roles : List UInt64) : SvmState :=
  let s := patched n.phase (place (pool n) 0 roles)
  { s with
    callerProgramId := programBytes, stackSp := 0x200001000, cpiHandler := token,
    callerSlotOrigDataLens := fun y => some (s.readU64 (y + 80)) }

/-- A state that is given as record the lengths in the headers of `s` and keeps the memory of `s`. -/
theorem recorded_as (s : SvmState) (id : List UInt8) (sp : UInt64) (h : (UInt64 → UInt8) → CpiInvocation →
    UInt64 × (UInt64 → UInt8))
    (linked : List (List UInt8)) (y : UInt64) :
    let t : SvmState := { s with
      callerProgramId := id, stackSp := sp, cpiHandler := h, linkedCalleeProgs := linked,
      callerSlotOrigDataLens := fun y => some (s.readU64 (y + 80)) }
    t.callerSlotOrigDataLens y = some (t.readU64 (y + 80)) := rfl

/-! ### The hypotheses can be met -/

theorem slot_at (s : SvmState) (k : Nat) (roles : List UInt64) (bound : k + roles.length ≤ 16) :
    (place s k roles).cpiHandler = s.cpiHandler ∧
    (∀ a : UInt64, a.toNat < arr.toNat + 8 * k ∨ arr.toNat + 8 * (k + roles.length) ≤ a.toNat → (place s k roles).mem a = s.mem a) ∧
    ∀ (j : Nat) (h : j < roles.length), (place s k roles).readU64 (arr + 8 * UInt64.ofNat (k + j)) = base roles[j] := by
  have where' (j : Nat) (h : j < 16) : (arr + 8 * UInt64.ofNat j).toNat = arr.toNat + 8 * j := by
    have a : arr.toNat = 0x300000000 := rfl
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat']; simp; omega
  have a : arr.toNat = 0x300000000 := rfl
  induction roles generalizing s k with
  | nil => exact ⟨rfl, fun _ _ => rfl, fun j h => absurd h (by simp)⟩
  | cons r rest ih =>
    simp only [List.length_cons] at bound
    have e := where' k (by omega)
    have w := wrote64 s (p := arr + 8 * UInt64.ofNat k) (v := base r) (by omega)
    obtain ⟨handled, outside, inside⟩ := ih (s.writeU64 (arr + 8 * UInt64.ofNat k) (base r)) (k + 1) (by omega)
    refine ⟨handled, fun x h => ?_, fun j h => ?_⟩
    · simp only [List.length_cons] at h
      exact (outside x (by omega)).trans (w.mem x (by omega))
    · cases j with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero]
        have f := where' k (by omega)
        refine Eq.trans ?_ (SvmState.readU64_writeU64_same s (arr + 8 * UInt64.ofNat k) (base r))
        exact read64_same (by omega) (fun y l m => outside y (by omega))
      | succ j =>
        have := inside j (by simpa using h)
        rwa [show k + 1 + j = k + (j + 1) by omega] at this

theorem world_mem (n : Numbers) (roles : List UInt64) (a : UInt64) :
    (world n roles).mem a = (patched n.phase (place (pool n) 0 roles)).mem a := by
  unfold world
  rfl

/-- `s` is the starting state with some other instruction data: the same bytes below the data and in the accounts. -/
structure Starts (n : Numbers) (roles : List UInt64) (s : SvmState) : Prop where
  mem : ∀ a : UInt64, a.toNat < data.toNat ∨ 0x400000000 ≤ a.toNat → s.mem a = (world n roles).mem a
  sp : s.stackSp = 0x200001000
  record : s.callerSlotOrigDataLens = (world n roles).callerSlotOrigDataLens

theorem starts (n : Numbers) (roles : List UInt64) : Starts n roles (world n roles) := ⟨fun _ _ => rfl, rfl, rfl⟩

theorem Starts.word {n : Numbers} {roles : List UInt64} {s : SvmState} (h : Starts n roles s) {q x : UInt64} (hq : 0x400000000 ≤ q.toNat)
    (fits : q.toNat + 8 ≤ 2 ^ 64) (e : GraduationProofs.seen q finals none = some x) : s.readU64 q = x := by
  refine Eq.trans ?_ (GraduationProofs.word (s := (place (pool n) 0 roles).writeU8 (base 1 + 88 + Crv.phase) n.phase) e fits (by decide))
  exact read64_same fits fun y l _ => (h.mem y (Or.inr (by omega))).trans (world_mem n roles y)

theorem Starts.phase {n : Numbers} {roles : List UInt64} {s : SvmState} (h : Starts n roles s) :
    s.readU8 (base 1 + 88 + Crv.phase) = n.phase :=
  ((h.mem _ (Or.inr (by decide))).trans (world_mem n roles _)).trans (patched_phase n.phase _)

/-- An account whose header and record both have the length `o`. -/
theorem sized_at {s : SvmState} {y o : UInt64} (record : s.callerSlotOrigDataLens y = some o) (now : s.readU64 (y + 80) = o)
    (small : o.toNat ≤ 10240) :
    Sized room s y := ⟨o, record, by rw [now]; omega, by unfold room; omega⟩

/-- The accounts of `sizes`, if their lengths are in the words `l` that a state was given last, and the state records what is in
    the headers. -/
theorem sized_all {s : SvmState} {l sizes : List (UInt64 × UInt64)} (record : ∀ y, s.callerSlotOrigDataLens y = some (s.readU64
    (y + 80)))
    (read : ∀ {q x : UInt64}, GraduationProofs.seen q l none = some x → q.toNat + 8 ≤ 2 ^ 64 → s.readU64 q = x)
    (all : ∀ w ∈ sizes, GraduationProofs.seen (base w.1 + 80) l none = some w.2 ∧ (base w.1 + 80).toNat + 8 ≤ 2 ^ 64 ∧
        w.2.toNat ≤ 10240) :
    ∀ w ∈ sizes, Sized room s (base w.1) := fun w m =>
  have now := read (all w m).1 (all w m).2.1
  sized_at ((record _).trans (congrArg some now)) now (all w m).2.2

theorem world_record (n : Numbers) (roles : List UInt64) (y : UInt64) :
    (world n roles).callerSlotOrigDataLens y = some ((world n roles).readU64 (y + 80)) :=
  recorded_as (patched n.phase (place (pool n) 0 roles)) programBytes 0x200001000 token
    (patched n.phase (place (pool n) 0 roles)).linkedCalleeProgs y

/-- Every account is `Sized`. -/
theorem Starts.sized {n : Numbers} {roles : List UInt64} {s : SvmState} (h : Starts n roles s) {r : UInt64} (l : r.toNat < 12) :
    Sized room s (base r) := by
  have all : ∀ w ∈ sizes, 0x400000000 ≤ (base w.1 + 80).toNat ∧ (base w.1 + 80).toNat + 8 ≤ 2 ^ 64 ∧
      GraduationProofs.seen (base w.1 + 80) finals none = some w.2 ∧ w.2.toNat ≤ 10240 := by decide
  have roles_ : ∀ i : Fin 12, UInt64.ofNat i ∈ sizes.map Prod.fst := by decide
  obtain ⟨w, m, e⟩ := List.mem_map.mp (roles_ ⟨r.toNat, l⟩)
  simp only [UInt64.ofNat_toNat] at e
  obtain ⟨low, fits, word, small⟩ := all w m
  rw [← e]
  refine sized_at ?_ (h.word low fits word) small
  rw [h.record]
  exact (world_record n roles _).trans (congrArg some ((starts n roles).word low fits word))

/-- The accounts that the calls of the instructions may write, by role. -/
def paid : List UInt64 := [2, 3, 5, 6, 7, 10]

/-- Accounts at the places of their roles are an `Input`, and `Spaced`. -/
theorem laid_out {s : SvmState} {roles : List UInt64} (sp : s.stackSp.toNat = 0x200001000) (len : roles.length ≤ 16) (low : ∀ r ∈ roles, r.toNat < 16)
    (slot : ∀ (i : UInt64) (l : i.toNat < roles.length), s.readU64 (arr + 8 * i) = base roles[i.toNat]) :
    Input s arr roles.length ∧ Spaced room s arr roles.length := by
  have at' (r : UInt64) (l : r.toNat < 16) : (base r).toNat = 0x400000000 + 0x8000 * r.toNat := by
    unfold base
    rw [UInt64.toNat_add, UInt64.toNat_mul]; simp; omega
  have role (i : Nat) (l : i < roles.length) : roles[i].toNat < 16 := low _ (List.getElem_mem l)
  have account' (r : UInt64) (l : r.toNat < 16) : Account (base r) := by
    have e := at' r l
    exact ⟨by rw [show ACC_MEM_LO.toNat = 0x400000000 from rfl]; omega, by omega⟩
  have apart (i j : UInt64) (hi : i.toNat < roles.length) (hj : j.toNat < roles.length) :
      base roles[i.toNat] = base roles[j.toNat] ∨ (base roles[i.toNat]).toNat + 0x8000 ≤ (base roles[j.toNat]).toNat ∨
        (base roles[j.toNat]).toNat + 0x8000 ≤ (base roles[i.toNat]).toNat := by
    have a := at' _ (role _ hi); have b := at' _ (role _ hj)
    by_cases e : roles[i.toNat].toNat = roles[j.toNat].toNat
    · exact Or.inl (congrArg base (UInt64.toNat_inj.mp e))
    · exact Or.inr (by omega)
  have z : extent = 10328 := rfl
  refine ⟨⟨?_, ?_, fun i l => ?_, fun i j hi hj => ?_⟩, fun i j hi hj => ?_⟩
  · rw [sp]; decide
  · rw [show arr.toNat = 0x300000000 from rfl, show ACC_MEM_LO.toNat = 0x400000000 from rfl]; omega
  · rw [slot i l]; exact account' _ (role _ l)
  · rw [slot i hi, slot j hj]
    rcases apart i j hi hj with e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  · rw [slot i hi, slot j hj]
    unfold CallFrame.Beside room PerpUpG0003.Steps.Aside
    rcases apart i j hi hj with e | e | e
    · exact ⟨Or.inl e, fun l => by rw [e] at l; omega⟩
    · exact ⟨Or.inr (Or.inl (by omega)), fun _ => by omega⟩
    · exact ⟨Or.inr (Or.inr (by omega)), fun l => by omega⟩

/-- The premises that all the theorems share hold in every such state, whatever the roles at the positions are. The key of
    the pool is none of the keys of the accounts `paid`. -/
theorem hypotheses_met {n : Numbers} {roles : List UInt64} {s : SvmState} (h : Starts n roles s) (len : roles.length ≤ 16)
    (low : ∀ r ∈ roles, r.toNat < 12) :
    Input s arr roles.length ∧ Near s data ∧ 4096 ≤ s.stackSp.toNat ∧ s.stackSp.toNat < ACC_MEM_LO.toNat ∧ Spaced room s arr roles.length ∧
    Lengths room s arr roles.length ∧ (∀ r ∈ paid, readPubkey s (base 1 + 8) ≠ readPubkey s (base r + 8)) ∧
    ∀ (i : UInt64) (l : i.toNat < roles.length), s.readU64 (arr + 8 * i) = base roles[i.toNat] := by
  have sp : s.stackSp.toNat = 0x200001000 := by rw [h.sp]; rfl
  obtain ⟨-, -, inside⟩ := slot_at (pool n) 0 roles (by omega)
  have slot (i : UInt64) (l : i.toNat < roles.length) : s.readU64 (arr + 8 * i) = base roles[i.toNat] := by
    have := inside i.toNat l
    rw [Nat.zero_add, UInt64.ofNat_toNat] at this
    refine Eq.trans ?_ this
    have a : arr.toNat = 0x300000000 := rfl
    have d : data.toNat = 0x300001000 := rfl
    have e : (arr + 8 * i).toNat = arr.toNat + 8 * i.toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_mul]; simp; omega
    exact read64_same (by omega) fun y _ m => ((h.mem y (Or.inl (by omega))).trans (world_mem n roles y)).trans (patched_low _ _ y (by omega))
  obtain ⟨inp, spaced⟩ := laid_out sp len (fun r m => Nat.lt_trans (low r m) (by decide)) slot
  refine ⟨inp, ⟨by rw [sp]; decide, by decide⟩, by rw [sp]; decide, by rw [sp]; decide, spaced,
    fun i l => by rw [slot i l]; exact h.sized (low _ (List.getElem_mem l)), fun r m e => ?_, slot⟩
  · have first : s.readU64 (base 1 + 8) = s.readU64 (base r + 8) := congrArg (·.w0) e
    rw [h.word (q := base 1 + 8) (x := curveWord) (by decide) (by decide) (by decide)] at first
    simp only [paid, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [h.word (q := base 2 + 8) (x := 0xbbbb) (by decide) (by decide) (by decide)] at first; exact absurd first (by decide)
    · rw [h.word (q := base 3 + 8) (x := 0xcccc) (by decide) (by decide) (by decide)] at first; exact absurd first (by decide)
    · rw [h.word (q := base 5 + 8) (x := 0xdddd) (by decide) (by decide) (by decide)] at first; exact absurd first (by decide)
    · rw [h.word (q := base 6 + 8) (x := 0xeeee) (by decide) (by decide) (by decide)] at first; exact absurd first (by decide)
    · rw [h.word (q := base 7 + 8) (x := 0xffff) (by decide) (by decide) (by decide)] at first; exact absurd first (by decide)
    · rw [h.word (q := base 10 + 8) (x := 0x1234) (by decide) (by decide) (by decide)] at first; exact absurd first (by decide)

/-! ### The instructions succeed, and broken ones contradict the conclusions -/

def after (r : SvmStep Unit) (check : SvmState → Bool) : Bool :=
  match r with
  | .ok _ t => check t
  | .err _ _ => false

def refused (r : SvmStep Unit) : Bool :=
  match r with
  | .ok _ _ => false
  | .err _ _ => true

def c : UInt64 := base 1 + 88
def amount (s : SvmState) (i : UInt64) : UInt64 := s.readU64 (base i + 88 + Tok.amount)
def withData (s : SvmState) (op : UInt8) (words : List (UInt64 × UInt64)) : SvmState :=
  putWords (s.writeU8 data op) words

theorem putWords_starts {n : Numbers} {roles : List UInt64} (l : List (UInt64 × UInt64)) :
    ∀ {s : SvmState}, Starts n roles s → (∀ w ∈ l, data.toNat ≤ w.1.toNat ∧ w.1.toNat + 8 ≤ 0x400000000) → Starts n roles (putWords s l) := by
  induction l with
  | nil => exact fun h _ => h
  | cons w rest ih =>
    intro s h low
    have here := low w List.mem_cons_self
    refine ih ⟨fun a q => ?_, h.sp, h.record⟩ fun v m => low v (List.mem_cons_of_mem _ m)
    exact ((wrote64 s (p := w.1) (v := w.2) (by omega)).mem a (by omega)).trans (h.mem a q)

theorem data_starts {n : Numbers} {roles : List UInt64} (op : UInt8) (l : List (UInt64 × UInt64))
    (low : ∀ w ∈ l, data.toNat ≤ w.1.toNat ∧ w.1.toNat + 8 ≤ 0x400000000) : Starts n roles (withData (world n roles) op l) := by
  have d : data.toNat = 0x300001000 := rfl
  refine putWords_starts l ⟨fun a q => ?_, rfl, rfl⟩ low
  exact (wrote8 (world n roles) (p := data) (v := op)).mem a (by omega)

#guard (pool {}).readU64 (base 1 + 8) == curveWord
#guard sizes.all fun w => (pool {}).readU64 (base w.1 + 80) == w.2

/-! #### A sale -/

def trade : List UInt64 := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
def sold : UInt64 := 10000000000
/-- The fee escrow of the pool that is traded on: a buffer that is not yet full, a pot, and what waits for the next sweep. -/
def filled : Numbers := { fees := 900000, buffer := 300000, pot := 500000, poolPart := 60000, protocol := 40000 }
def selling : SvmState := withData (world filled trade) 3 [(data + 1, sold), (data + 9, 0)]
def saleTakes : UInt64 :=
  saleOut sold (selling.readU64 (base 2 + 88 + Mint.supply)) (selling.readU64 (c + Crv.reserve))
    (selling.readU64 (c + Crv.virtualQuote)) (selling.readU64 (c + Crv.virtualShares))
def saleCharge : UInt64 := saleFee saleTakes 100
def salePart : UInt64 :=
  CurveRecord.partAmount (CurveRecord.potAfter selling (base 1) saleCharge) sold filled.supply (CurveRecord.issuedOf selling (base 1))

/-- The premises of `sell_pays` hold in `selling`. -/
theorem selling_met : Input selling arr 9 ∧ Near selling data ∧ 4096 ≤ selling.stackSp.toNat ∧ selling.stackSp.toNat < ACC_MEM_LO.toNat ∧
    Spaced room selling arr 9 ∧ Lengths room selling arr 9 ∧ KeyApart selling arr 1 tradeWrites := by
  have h := hypotheses_met (data_starts (n := filled) (roles := trade) 3 [(data + 1, sold), (data + 9, 0)] (by decide)) (by decide) (by simp [trade])
  obtain ⟨inp, d, deep, top, spaced, lens, keys, slot⟩ := h
  change ∀ (i : UInt64) (l : i.toNat < 10), _ at slot
  have keyed : KeyApart selling arr 1 tradeWrites := by
    intro j m
    rw [show selling.readU64 (arr + 8 * 1) = base 1 from slot 1 (by decide)]
    simp only [tradeWrites, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl
    · rw [show selling.readU64 (arr + 8 * 2) = base 2 from slot 2 (by decide)]; exact keys 2 (by decide)
    · rw [show selling.readU64 (arr + 8 * 3) = base 3 from slot 3 (by decide)]; exact keys 3 (by decide)
    · rw [show selling.readU64 (arr + 8 * 5) = base 5 from slot 5 (by decide)]; exact keys 5 (by decide)
    · rw [show selling.readU64 (arr + 8 * 6) = base 6 from slot 6 (by decide)]; exact keys 6 (by decide)
    · rw [show selling.readU64 (arr + 8 * 7) = base 7 from slot 7 (by decide)]; exact keys 7 (by decide)
  exact ⟨⟨inp.low, by decide, fun i l => inp.acc i (Nat.lt_succ_of_lt l), fun i j a b => inp.apart i j (Nat.lt_succ_of_lt a) (Nat.lt_succ_of_lt b)⟩,
    d, deep, top,
    fun i j a b => spaced i j (Nat.lt_succ_of_lt a) (Nat.lt_succ_of_lt b), fun i l => lens i (Nat.lt_succ_of_lt l), keyed⟩

def owes (s : SvmState) : Nat := CurveRecord.owed s (base 1)

/-- What `sell_pays` says about the record, and the balances after the stand-in's transfers. -/
def saleHolds (t : SvmState) : Bool :=
  (t.readU64 (c + Crv.reserve)).toNat + saleTakes.toNat == (selling.readU64 (c + Crv.reserve)).toNat &&
  owes t + salePart.toNat == owes selling + saleCharge.toNat && t.readU64 (c + Crv.buffer) == filled.buffer &&
  amount t 5 == amount selling 5 - saleTakes && amount t 6 == amount selling 6 + (saleTakes - saleCharge) + salePart &&
  amount t 7 == amount selling 7 + saleCharge - salePart

#guard saleTakes > 0 && saleCharge > 0 && salePart > 0
#guard after (sell arr data prog selling) saleHolds

/-- The middle of a sale, with the amount that the record takes from the reserve and the part that leaves the pot. -/
def sellWith (recorded : UInt64 → UInt64 → UInt64) (paid : UInt64 → UInt64) (arr data program : UInt64) : SolanaM Unit := do
  let curve ← Curve.acc arr 1
  let c ← curveRecord curve program
  let shares ← loadU64 data 1
  let outstanding ← Curve.supply (← Curve.acc arr 2)
  let out ← mulDiv64 shares (← loadU64 c Crv.virtualQuote) (← add (← loadU64 c Crv.virtualShares) shares)
  let fee := saleFee out (← loadU64 c Crv.feeBps)
  shareFee c fee
  let part ← takePart c shares outstanding
  sellSettle arr shares (out - fee) fee
  payPart arr (paid part)
  sellRecord c shares (recorded out fee) fee
  capPot c

#guard after (sellWith (fun out _ => out) id arr data prog selling) saleHolds
-- Broken: the record takes only the net amount from the reserve.
#guard after (sellWith (fun out fee => out - fee) id arr data prog selling) fun t => !saleHolds t
-- Broken: the seller's part leaves the counters but not the escrow.
#guard after (sellWith (fun out _ => out) (fun _ => 0) arr data prog selling) fun t => !saleHolds t

/-! #### A purchase -/

def buying : SvmState := withData (world filled trade) 2 [(data + 1, 10000000), (data + 9, 10200000), (data + 17, 1), (data + 25, 0), (data + 29, 0)]
def boughtNet : UInt64 := 10000000
def boughtFee : UInt64 := 100000
def bought : UInt64 := UInt64.ofNat (boughtNet.toNat * (4000 * target - filled.supply).toNat / (19 * target + filled.reserve + boughtNet).toNat)
def boughtEntry : UInt64 := CurveRecord.entryAmount buying (base 1) bought

/-- The premises of `buy_pays` hold in `buying`. -/
theorem buying_met : Input buying arr 10 ∧ Near buying data ∧ 2048 ≤ buying.stackSp.toNat ∧ buying.stackSp.toNat < ACC_MEM_LO.toNat ∧
    data.toNat + 37 ≤ (buying.readU64 (arr + 8 * 1)).toNat ∧ Spaced room buying arr 10 ∧ Lengths room buying arr 10 ∧
    KeyApart buying arr 1 tradeWrites := by
  have h := hypotheses_met (data_starts (n := filled) (roles := trade) 2
    [(data + 1, 10000000), (data + 9, 10200000), (data + 17, 1), (data + 25, 0), (data + 29, 0)] (by decide)) (by decide) (by simp [trade])
  obtain ⟨inp, d, deep, top, spaced, lens, keys, slot⟩ := h
  have deep2 := Nat.le_trans (show 2048 ≤ 4096 by decide) deep
  change ∀ (i : UInt64) (l : i.toNat < 10), _ at slot
  have keyed : KeyApart buying arr 1 tradeWrites := by
    intro j m
    rw [show buying.readU64 (arr + 8 * 1) = base 1 from slot 1 (by decide)]
    simp only [tradeWrites, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl
    · rw [show buying.readU64 (arr + 8 * 2) = base 2 from slot 2 (by decide)]; exact keys 2 (by decide)
    · rw [show buying.readU64 (arr + 8 * 3) = base 3 from slot 3 (by decide)]; exact keys 3 (by decide)
    · rw [show buying.readU64 (arr + 8 * 5) = base 5 from slot 5 (by decide)]; exact keys 5 (by decide)
    · rw [show buying.readU64 (arr + 8 * 6) = base 6 from slot 6 (by decide)]; exact keys 6 (by decide)
    · rw [show buying.readU64 (arr + 8 * 7) = base 7 from slot 7 (by decide)]; exact keys 7 (by decide)
  have one : buying.readU64 (arr + 8 * 1) = base 1 := slot 1 (by decide)
  exact ⟨inp, d, deep2, top,
    by rw [one]; decide, spaced, lens, keyed⟩

/-- What `buy_pays` says about the record, and the balances after the stand-in's transfers: the reserve grows by the net amount, the
    fee escrow and what it owes by fee and entry, and the buffer takes the whole fee while it is not full. -/
def buyHolds (t : SvmState) : Bool :=
  t.readU64 (c + Crv.reserve) == buying.readU64 (c + Crv.reserve) + boughtNet &&
  owes t == owes buying + boughtEntry.toNat + boughtFee.toNat && t.readU64 (c + Crv.buffer) == filled.buffer + boughtFee &&
  amount t 3 == amount buying 3 + bought &&
  amount t 5 == amount buying 5 + boughtNet && amount t 7 == amount buying 7 + (boughtFee + boughtEntry)

#guard boughtEntry.toNat == (filled.pot.toNat * bought.toNat + filled.supply.toNat - 1) / filled.supply.toNat && boughtEntry > 0
#guard after (buy arr data prog buying) buyHolds
-- one atom less than price, fee and entry, or another epoch, number of the reset or release: refused
#guard after (buy arr data prog (buying.writeU64 (data + 9) (boughtNet + boughtFee + boughtEntry))) buyHolds
#guard refused (buy arr data prog (buying.writeU64 (data + 9) (boughtNet + boughtFee + boughtEntry - 1)))
#guard refused (buy arr data prog (buying.writeU16 (data + 25) 1))
#guard refused (buy arr data prog (buying.writeU16 (data + 27) 1))
#guard refused (buy arr data prog (buying.writeU64 (data + 29) 1))

/-- Broken: the buyer does not pay the entry that the record adds to the pot. -/
def buyWithoutEntry (arr program : UInt64) : SolanaM Unit := do
  let c ← curveRecord (← Curve.acc arr 1) program
  buySettle arr boughtNet boughtFee bought
  buyRecord c boughtNet bought
  buyFee c boughtEntry boughtFee

#guard after (buyWithoutEntry arr prog buying) fun t => !buyHolds t

/-- Broken: the fee is recorded as part of the reserve. -/
def buyKeepsFee (arr data program : UInt64) : SolanaM Unit := do
  buy arr data program
  let c ← curveRecord (← Curve.acc arr 1) program
  storeU64 c Crv.reserve ((← loadU64 c Crv.reserve) + boughtFee)

#guard after (buyKeepsFee arr data prog buying) fun t => !buyHolds t

/-! #### Reopen -/

def frozen (now : UInt64) : SvmState := world { phase := phaseFrozen, frozenAt := 1000, now := now } [1]

/-- The conclusion of `reopen_runs`. -/
def reopenHolds (s t : SvmState) : Bool :=
  s.readU8 (c + Crv.phase) == phaseFrozen &&
  decide ((s.readU64 (c + Crv.frozenAt) ^^^ signBit) ≤ (s.unixTimestamp ^^^ signBit)) &&
  decide (REOPEN_DELAY_SECONDS ≤ (s.unixTimestamp ^^^ signBit) - (s.readU64 (c + Crv.frozenAt) ^^^ signBit)) &&
  t.readU8 (c + Crv.phase) == phaseOpen && t.readU64 (c + Crv.reserve) == s.readU64 (c + Crv.reserve)

#guard after (reopen arr prog (frozen 2000)) (reopenHolds (frozen 2000))
#guard refused (reopen arr prog (frozen 1100))

/-- Broken: no waiting time. -/
def reopenAtOnce (arr program : UInt64) : SolanaM Unit := do
  let c ← curveRecord (← Curve.acc arr 0) program
  storeU8 c Crv.phase phaseOpen

#guard after (reopenAtOnce arr prog (frozen 1100)) fun t => !reopenHolds (frozen 1100) t

/-! #### The recovery reset -/

def left (supply : UInt64) (overtaken : UInt8 := 0) : Numbers := { filled with supply := supply, overtaken := overtaken }
def resetting (supply : UInt64) : SvmState := world (left supply) [1, 2, 5, 7, 4, 8]

/-- The premises of `reset_pays` hold in `resetting`, and so do those under which its `Stable` says
    that the accounts keep their addresses. They hold for every supply, also for one with which the run is refused. -/
theorem resetting_met (supply : UInt64) : Input (resetting supply) arr 6 ∧ 1024 ≤ (resetting supply).stackSp.toNat ∧
    (resetting supply).stackSp.toNat < ACC_MEM_LO.toNat ∧ Spaced room (resetting supply) arr 6 ∧
    Lengths room (resetting supply) arr 6 ∧ KeyApart (resetting supply) arr 0 resetWrites := by
  obtain ⟨inp, -, deep, top, spaced, lens, keys, slot⟩ := hypotheses_met (starts (left supply) [1, 2, 5, 7, 4, 8]) (by decide)
      (by simp)
  change ∀ (i : UInt64) (l : i.toNat < 6), _ at slot
  have deep1 := Nat.le_trans (show 1024 ≤ 4096 by decide) deep
  refine ⟨inp, deep1, top, spaced, lens, ?_⟩
  intro j m
  rw [show (resetting supply).readU64 (arr + 8 * 0) = base 1 from slot 0 (by decide)]
  simp only [resetWrites, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · rw [show (resetting supply).readU64 (arr + 8 * 2) = base 5 from slot 2 (by decide)]; exact keys 5 (by decide)
  · rw [show (resetting supply).readU64 (arr + 8 * 3) = base 7 from slot 3 (by decide)]; exact keys 7 (by decide)

/-- What `reset_pays` says about the record, and the balances after the stand-in's transfers. -/
def resetHolds (s t : SvmState) : Bool :=
  s.readU64 (base 2 + 88 + Mint.supply) == 0 && t.readU64 (c + Crv.reserve) == 0 && t.readU64 (c + Crv.pot) == 0 &&
  owes t == owes s + (s.readU64 (c + Crv.reserve)).toNat &&
  (s.readU8 (c + Crv.overtaken) != 0 || t.readU64 (c + Crv.buffer) == s.readU64 (c + Crv.buffer)) &&
  amount t 5 == amount s 5 - s.readU64 (c + Crv.reserve) && amount t 7 == amount s 7 + s.readU64 (c + Crv.reserve)

#guard after (recoveryReset arr prog (resetting 0)) (resetHolds (resetting 0))
#guard refused (recoveryReset arr prog (resetting 5))
-- an overtaken curve never starts again: its buffer and its part of the pool are ownerless
#guard after (recoveryReset arr prog (world (left 0 1) [1, 2, 5, 7, 4, 8])) fun t =>
  resetHolds (world (left 0 1) [1, 2, 5, 7, 4, 8]) t && CurveRecord.kept t (base 1) == 0

/-- Broken: no look at the supply of shares. -/
def resetWithHolders (arr program : UInt64) : SolanaM Unit := do
  let curve ← Curve.acc arr 0
  let c ← curveRecord curve program
  let reserve ← loadU64 c Crv.reserve
  let args ← stackAlloc 16
  storeU64 args 0 (← Curve.acc arr 4)
  storeU64 args 8 reserve
  moveExactly (← Curve.acc arr 5) (← Curve.acc arr 2) (← Curve.acc arr 3) curve args
  resetRecord c reserve

#guard after (resetWithHolders arr prog (resetting 5)) fun t => !resetHolds (resetting 5) t

/-- Broken: the reserve moves into the fee escrow, and nobody counts it. -/
def resetUncounted (arr program : UInt64) : SolanaM Unit := do
  let c ← curveRecord (← Curve.acc arr 0) program
  let reserve ← loadU64 c Crv.reserve
  recoveryReset arr program
  storeU64 c Crv.ownerlessHeld ((← loadU64 c Crv.ownerlessHeld) - reserve)

#guard after (resetUncounted arr prog (resetting 0)) fun t => !resetHolds (resetting 0) t

/-! #### A sweep -/

def swept : Numbers :=
  { escrow := 100000005, fees := 12000000, buffer := 800000, pot := 5000000, poolPart := 1000000, protocol := 3000000, ownerless := 200000 }
def sweeping : SvmState := world swept [1, 5, 7, 4, 10, 8, 11]

/-- The premises of `sweep_pays` hold in `sweeping`, except that the run succeeds, which a `#guard` below evaluates. -/
theorem sweeping_met : Input sweeping arr 7 ∧ 4096 ≤ sweeping.stackSp.toNat ∧ sweeping.stackSp.toNat < ACC_MEM_LO.toNat ∧
    sweeping.readU8 (sweeping.readU64 (arr + 8 * 0) + 88 + Crv.phase) ≠ phaseGraduated ∧ Spaced room sweeping arr 7 ∧
    KeyApart sweeping arr 0 sweepWrites ∧ Lengths room sweeping arr 7 := by
  have start := starts swept [1, 5, 7, 4, 10, 8, 11]
  obtain ⟨inp, -, deep, top, spaced, lens, keys, slot⟩ := hypotheses_met start (by decide) (by simp)
  change ∀ (i : UInt64) (l : i.toNat < 7), _ at slot
  have none_ : sweeping.readU64 (arr + 8 * 0) = base 1 := slot 0 (by decide)
  refine ⟨inp, deep, top, ?_, spaced, ?_, lens⟩
  · rw [none_, show sweeping.readU8 (base 1 + 88 + Crv.phase) = _ from start.phase]; decide
  · intro j m
    rw [none_]
    simp only [sweepWrites, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · rw [show sweeping.readU64 (arr + 8 * 1) = base 5 from slot 1 (by decide)]; exact keys 5 (by decide)
    · rw [show sweeping.readU64 (arr + 8 * 2) = base 7 from slot 2 (by decide)]; exact keys 7 (by decide)
    · rw [show sweeping.readU64 (arr + 8 * 4) = base 10 from slot 4 (by decide)]; exact keys 10 (by decide)

/-- What `sweep_pays` says about the record, and the balances after the stand-in's transfers: the surplus leaves the escrow, and all but
    buffer, pot and part of the pool the fee escrow. -/
def sweepHolds (s t : SvmState) : Bool :=
  t.readU64 (c + Crv.reserve) == s.readU64 (c + Crv.reserve) && amount t 5 == s.readU64 (c + Crv.reserve) &&
  t.readU64 (c + Crv.buffer) == 800000 && t.readU64 (c + Crv.pot) == 5000000 && t.readU64 (c + Crv.poolPart) == 1000000 &&
  t.readU64 (c + Crv.protocol) == 0 && t.readU64 (c + Crv.ownerlessHeld) == 0 &&
  amount t 7 == 6800000 && amount t 10 == amount s 10 + 5 + 5200000

#guard after (sweep arr prog sweeping) (sweepHolds sweeping)

/-- Broken: the whole escrow leaves. -/
def sweepAll (arr program : UInt64) : SolanaM Unit := do
  let c ← curveRecord (← Curve.acc arr 0) program
  sweepEscrow arr c (← Curve.acc arr 1) (← Curve.balance (← Curve.acc arr 1))

#guard after (sweepAll arr prog sweeping) fun t => !sweepHolds sweeping t

/-- Broken: a sweep that leaves only the buffer. -/
def sweepPot (arr program : UInt64) : SolanaM Unit := do
  let c ← curveRecord (← Curve.acc arr 0) program
  sweep arr program
  sweepEscrow arr c (← Curve.acc arr 2) (← loadU64 c Crv.pot)

#guard after (sweepPot arr prog sweeping) fun t => !sweepHolds sweeping t
-- an escrow that holds less than the record counts is not swept
#guard refused (sweep arr prog (world { swept with fees := 9999999 } [1, 5, 7, 4, 10, 8, 11]))
#guard after (sweep arr prog (world { swept with fees := 10000000 } [1, 5, 7, 4, 10, 8, 11])) fun t => amount t 7 == 6800000

end PerpUpG0004.CurveChecks
