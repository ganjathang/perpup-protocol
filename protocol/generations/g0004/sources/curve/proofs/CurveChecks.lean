/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Checks on the headline theorems of CurveHandlers.lean: their hypotheses can be met, the instructions succeed from a
  state that meets them, and a broken version of an instruction contradicts the conclusion.

  The state is built here: one pool, its accounts, and a stand-in for the Token program that moves balances. The theorems
  below prove that this state and this stand-in satisfy the hypotheses. The `#guard` lines execute the compiled Lean of
  the instructions on it; they are tests by evaluation, not proofs.
-/
import PerpUpG0004.CurveHandlers

namespace PerpUpG0004.CurveChecks

open LeanSVM LeanSVM.CPI LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.DslArith PerpUpG0004.Curve PerpUpG0004.CurveHandlers PerpUpG0003.Steps PerpUpG0003.Payment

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
  feeHeld : UInt64 := 0
  frozenAt : UInt64 := 0
  now : UInt64 := 2000

def target : UInt64 := 1000000000

def curveBump : UInt8 := 254
def configBump : UInt8 := 254

/-- The address the program derives for the pool, computed as `indexedDiff` computes it. -/
def curveAddress (mint : UInt64) : SolanaM Words := do
  let s ← stackAlloc 168
  addressTail s curveTag curveBump
  storeU16 s 8 0
  part (s + 40) 0 s 4
  part (s + 40) 1 mint 32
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
    (c + Crv.feeHeld, n.feeHeld), (c + Crv.frozenAt, n.frozenAt)]
  let s := (s.writeU8 (c + Crv.phase) n.phase).writeU8 (c + Crv.bump) curveBump
  let s := putKey (putKey (putKey s (c + Crv.mint) mintKey) (c + Crv.shareMint) sharesKey) (c + Crv.escrow) escrowKey
  let s := putKey (putKey s (c + Crv.feeEscrow) feeKey) (c + Crv.payer) payerKey
  let s := putKey s (base 1 + 8) (derived (curveAddress (c + Crv.mint)) s)
  let curve := derived (curveAddress (c + Crv.mint)) s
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

def patched (s : SvmState) : SvmState :=
  ((s.writeU64 (base 8 + 8) TOKEN_PROGRAM_0).writeU64 (base 1 + 40) programId.1).writeU64 (base 1 + 80) curveSize

/-- The three words that `patched` writes, and what it leaves alone. -/
theorem patched_reads (s : SvmState) :
    (patched s).readU64 (base 8 + 8) = TOKEN_PROGRAM_0 ∧ (patched s).readU64 (base 1 + 40) = programId.1 ∧
      (patched s).readU64 (base 1 + 80) = curveSize ∧ ∀ y : UInt64, y.toNat < 0x400000000 → (patched s).mem y = s.mem y := by
  have a : (base 8 + 8).toNat = 0x400040008 := rfl
  have b : (base 1 + 40).toNat = 0x400008028 := rfl
  have c : (base 1 + 80).toNat = 0x400008050 := rfl
  unfold patched
  have w1 := wrote64 s (p := base 8 + 8) (v := TOKEN_PROGRAM_0) (by omega)
  have w2 := wrote64 (s.writeU64 (base 8 + 8) TOKEN_PROGRAM_0) (p := base 1 + 40) (v := programId.1) (by omega)
  have w3 := wrote64 ((s.writeU64 (base 8 + 8) TOKEN_PROGRAM_0).writeU64 (base 1 + 40) programId.1) (p := base 1 + 80) (v := curveSize) (by omega)
  refine ⟨?_, ?_, SvmState.readU64_writeU64_same .., fun y l =>
    (w3.mem y (by omega)).trans ((w2.mem y (by omega)).trans (w1.mem y (by omega)))⟩
  · exact (w3.r64 (by omega) (by omega)).trans ((w2.r64 (by omega) (by omega)).trans (SvmState.readU64_writeU64_same ..))
  · exact (w3.r64 (by omega) (by omega)).trans (SvmState.readU64_writeU64_same ..)

/-- The state an instruction starts in. The length of the curve record, its owner and the address of the Token program
    are written once more at the end, so that the theorems below read them without unfolding the whole state. -/
def world (n : Numbers) (roles : List UInt64) : SvmState :=
  { patched (place (pool n) 0 roles) with
    callerProgramId := programBytes, stackSp := 0x200001000, cpiHandler := token }

/-- Reading the memory of a starting state is reading the patched memory. Stated once, so that no proof below has to
    unfold the state. -/
theorem world_read (n : Numbers) (roles : List UInt64) (p : UInt64) :
    (world n roles).readU64 p = (patched (place (pool n) 0 roles)).readU64 p := by
  unfold world SvmState.readU64
  rfl

/-! ### The hypotheses can be met -/

theorem over_outside (m : UInt64 → UInt8) (inv : CpiInvocation) (a : UInt64) (l : List UInt64)
    (h : ∀ f ∈ l, ¬ (f ≤ a ∧ a < f + 8)) : over m inv a l = m a := by
  induction l with
  | nil => rfl
  | cons f r ih =>
    rw [over, ite_eq_right (h f List.mem_cons_self)]
    exact ih fun g hg => h g (List.mem_cons_of_mem _ hg)

/-- The stand-in leaves alone every byte of the first 120 of every account. -/
theorem token_head (m : UInt64 → UInt8) (inv : CpiInvocation) (i a : UInt64) (hi : i.toNat < 16)
    (l : (base i).toNat + 8 ≤ a.toNat) (r : a.toNat < (base i).toNat + 120) : (token m inv).2 a = m a := by
  have at' : (base i).toNat = 0x400000000 + 0x8000 * i.toNat := by
    unfold base
    rw [UInt64.toNat_add, UInt64.toNat_mul]; simp; omega
  refine over_outside m inv a fields fun f hf ⟨x, y⟩ => ?_
  have x' := UInt64.le_iff_toNat_le.mp x
  have y' := UInt64.lt_iff_toNat_lt.mp y
  simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at x' y' <;> omega

/-- The record of the curve, data and all, is not among the words it writes. -/
theorem token_record (m : UInt64 → UInt8) (inv : CpiInvocation) (a : UInt64) (h : Record (base 1) a) : (token m inv).2 a = m a := by
  have at' : (base 1).toNat = 0x400008000 := rfl
  have size : curveSize.toNat = 576 := rfl
  obtain ⟨l, r, -⟩ := h
  refine over_outside m inv a fields fun f hf ⟨x, y⟩ => ?_
  have x' := UInt64.le_iff_toNat_le.mp x
  have y' := UInt64.lt_iff_toNat_lt.mp y
  simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at x' y' <;> omega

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

/-- In the world of these checks, the program passed as the Token program is not the program that owns the curve,
    whatever handler it runs. -/
theorem hypotheses_other (n : Numbers) (roles : List UInt64) (s : SvmState) (same : ∀ p, s.readU64 p = (world n roles).readU64 p) :
    readPubkey s (base 8 + 8) ≠ readPubkey s (base 1 + 40) := by
  intro e
  have first : s.readU64 (base 8 + 8) = s.readU64 (base 1 + 40) := congrArg (·.w0) e
  have r := patched_reads (place (pool n) 0 roles)
  rw [same, same, world_read, world_read, r.1, r.2.1] at first
  exact absurd first (by decide)

/-- The hypotheses of the theorems of CurveHandlers about the accounts, the instruction data, the stack and the two
    assumed runtime rules hold together: for every account array whose positions hold roles below 16, with the curve
    record at position `p` and the Token program at position `q`. -/
theorem hypotheses_met (n : Numbers) (roles : List UInt64) (len : roles.length ≤ 16) (low : ∀ r ∈ roles, r.toNat < 16) :
    Input (world n roles) arr roles.length ∧ Near (world n roles) data ∧ 4096 ≤ (world n roles).stackSp.toNat ∧
    Shielded (world n roles) (readPubkey (world n roles) (base 1 + 40)) (base 8) (base 1) ∧
    AddressesKept (world n roles) (Slots (world n roles) arr roles.length) ∧ data.toNat + 37 ≤ (base 1).toNat := by
  have sp : (world n roles).stackSp.toNat = 0x200001000 := rfl
  have handler : (world n roles).cpiHandler = token := rfl
  obtain ⟨-, -, inside⟩ := slot_at (pool n) 0 roles (by omega)
  have slot (i : UInt64) (h : i.toNat < roles.length) : (world n roles).readU64 (arr + 8 * i) = base roles[i.toNat] := by
    have := inside i.toNat h
    rw [Nat.zero_add, UInt64.ofNat_toNat] at this
    refine Eq.trans ?_ this
    have a : arr.toNat = 0x300000000 := rfl
    have e : (arr + 8 * i).toNat = arr.toNat + 8 * i.toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_mul]; simp; omega
    have b : (base 1 + 80).toNat = 0x400008050 := rfl
    have r := (patched_reads (place (pool n) 0 roles)).2.2.2
    exact read64_same (by omega) (fun y l m => r y (by omega))
  have size : (world n roles).readU64 (base 1 + 80) = curveSize :=
    (world_read n roles _).trans (patched_reads (place (pool n) 0 roles)).2.2.1
  have at' (r : UInt64) (h : r.toNat < 16) : (base r).toNat = 0x400000000 + 0x8000 * r.toNat := by
    unfold base
    rw [UInt64.toNat_add, UInt64.toNat_mul]; simp; omega
  have role (i : Nat) (h : i < roles.length) : roles[i].toNat < 16 := low _ (List.getElem_mem h)
  have account' (r : UInt64) (h : r.toNat < 16) : Account (base r) := by
    have e := at' r h
    exact ⟨by rw [show ACC_MEM_LO.toNat = 0x400000000 from rfl]; omega, by omega⟩
  refine ⟨⟨?_, ?_, fun i h => ?_, fun i j hi hj => ?_⟩, ⟨?_, ?_⟩, by omega, ?_, ?_, by decide⟩
  · rw [sp]; decide
  · rw [show arr.toNat = 0x300000000 from rfl, show ACC_MEM_LO.toNat = 0x400000000 from rfl]; omega
  · rw [slot i h]; exact account' _ (role _ h)
  · rw [slot i hi, slot j hj]
    have a := at' _ (role _ hi); have b := at' _ (role _ hj)
    have z : extent = 10328 := rfl
    by_cases e : roles[i.toNat].toNat = roles[j.toNat].toNat
    · exact Or.inl (congrArg base (UInt64.toNat_inj.mp e))
    · exact Or.inr (by omega)
  · rw [sp]; decide
  · decide
  · refine ⟨fun _ _ _ m inv _ _ _ _ a w => ?_, rfl, size, account' 1 (by decide), account' 8 (by decide), hypotheses_other n roles (world n roles) (fun _ => rfl)⟩
    rw [handler]
    rcases w with w | ⟨l, r⟩
    · exact token_record _ _ _ w
    · exact token_head _ _ 8 _ (by decide) l (by omega)
  · intro m inv x ⟨i, h, e⟩ _ _ _ a l r
    rw [handler, e, slot i h] at *
    exact token_head _ _ _ _ (role _ h) l (by omega)

/-- Any state with the memory of a starting state and the runtime's built-in programs. -/
theorem builtin_met (n : Numbers) (roles : List UInt64) (s : SvmState) (handled : s.cpiHandler = defaultCpiHandler)
    (same : ∀ p, s.readU64 p = (world n roles).readU64 p) :
    Shielded s (readPubkey s (base 1 + 40)) (base 8) (base 1) ∧ AddressesKept s (Slots s arr roles.length) := by
  refine ⟨⟨undisturbed_builtin handled _ _ _, rfl, ?_, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ?_⟩, addressesKept_builtin handled _⟩
  · rw [same, world_read]; exact (patched_reads _).2.2.1
  · exact hypotheses_other n roles s same

theorem handled_reads (w : SvmState) (handler : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)) (p : UInt64) :
    { w with cpiHandler := handler }.readU64 p = w.readU64 p := rfl

/-- **The same with the runtime's built-in programs.** The two runtime rules are not assumed here: the default handler of
    lean-svm obeys them (`undisturbed_builtin`, `addressesKept_builtin`), in this world as in every other. -/
theorem hypotheses_met_builtin (n : Numbers) (roles : List UInt64) :
    ∃ s : SvmState, s.cpiHandler = defaultCpiHandler ∧ (∀ p, s.readU64 p = (world n roles).readU64 p) ∧
      Shielded s (readPubkey s (base 1 + 40)) (base 8) (base 1) ∧ AddressesKept s (Slots s arr roles.length) := by
  have r := handled_reads (world n roles) defaultCpiHandler
  generalize e : { world n roles with cpiHandler := defaultCpiHandler } = s at r
  have handled : s.cpiHandler = defaultCpiHandler := by rw [← e]
  exact ⟨s, handled, r, builtin_met n roles s handled r⟩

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

/-! #### A sale -/

def trade : List UInt64 := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
def sold : UInt64 := 10000000000
def selling : SvmState := withData (world {} trade) 3 [(data + 1, sold), (data + 9, 0)]
def saleTakes : UInt64 :=
  saleOut sold (selling.readU64 (base 2 + 88 + Mint.supply)) (selling.readU64 (c + Crv.reserve))
    (selling.readU64 (c + Crv.virtualQuote)) (selling.readU64 (c + Crv.virtualShares))
def saleCharge : UInt64 := saleFee saleTakes 100

/-- The conclusion of `sell_runs` about the pool record, and the balances its two payments lead to. -/
def saleHolds (t : SvmState) : Bool :=
  (t.readU64 (c + Crv.reserve)).toNat + saleTakes.toNat == (selling.readU64 (c + Crv.reserve)).toNat &&
  amount t 5 == amount selling 5 - saleTakes && amount t 6 == amount selling 6 + (saleTakes - saleCharge) &&
  amount t 7 == amount selling 7 + saleCharge

#guard saleTakes > 0 && saleCharge > 0
#guard after (sell arr data prog selling) saleHolds

/-- Broken: the record takes only the net amount from the reserve. -/
def sellNet (arr data program : UInt64) : SolanaM Unit := do
  tradeAccounts arr
  let curve ← Curve.acc arr 1
  let c ← curveRecord curve program
  let shares ← loadU64 data 1
  let outstanding ← Curve.supply (← Curve.acc arr 2)
  let reserve ← loadU64 c Crv.reserve
  let out ← mulDiv64 shares (← loadU64 c Crv.virtualQuote) (← add (← loadU64 c Crv.virtualShares) shares)
  let fee := saleFee out (← loadU64 c Crv.feeBps)
  sellSettle arr shares (out - fee) fee
  sellRecord c shares (out - fee) fee
  if shares == outstanding && reserve == 0 then startCurve c

#guard after (sellNet arr data prog selling) fun t => !saleHolds t

/-! #### A purchase -/

def buying : SvmState := withData (world {} trade) 1 [(data + 1, 10000000), (data + 9, 0), (data + 21, 0), (data + 29, 0)]
def boughtNet : UInt64 := 9900990
def boughtFee : UInt64 := 99010

/-- The conclusion of `buy_runs`: the reserve grows by the net amount, and the fee goes to the fee escrow. -/
def buyHolds (t : SvmState) : Bool :=
  t.readU64 (c + Crv.reserve) == buying.readU64 (c + Crv.reserve) + boughtNet &&
  amount t 5 == amount buying 5 + boughtNet && amount t 7 == amount buying 7 + boughtFee

#guard after (buy arr data prog buying) buyHolds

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

def resetting (supply : UInt64) : SvmState := world { supply := supply } [1, 2, 5, 7, 4, 8]

/-- The conclusion of `reset_runs`. -/
def resetHolds (s t : SvmState) : Bool :=
  s.readU64 (base 2 + 88 + Mint.supply) == 0 && t.readU64 (c + Crv.reserve) == 0 &&
  amount t 5 == amount s 5 - s.readU64 (c + Crv.reserve) && amount t 7 == amount s 7 + s.readU64 (c + Crv.reserve)

#guard after (recoveryReset arr prog (resetting 0)) (resetHolds (resetting 0))
#guard refused (recoveryReset arr prog (resetting 5))

/-- Broken: no look at the supply of shares. -/
def resetWithHolders (arr program : UInt64) : SolanaM Unit := do
  let curve ← Curve.acc arr 0
  let c ← curveRecord curve program
  let reserve ← loadU64 c Crv.reserve
  let args ← stackAlloc 16
  storeU64 args 0 (← Curve.acc arr 4)
  storeU64 args 8 reserve
  moveExactly (← Curve.acc arr 5) (← Curve.acc arr 2) (← Curve.acc arr 3) curve args
  startCurve c

#guard after (resetWithHolders arr prog (resetting 5)) fun t => !resetHolds (resetting 5) t

/-! #### A sweep -/

def sweeping : SvmState := world { escrow := 100000005, fees := 12000000, feeHeld := 10000000 } [1, 5, 7, 4, 10, 8, 11]

/-- The conclusion of `sweep_runs`: only the surplus leaves the escrow, the fees up to the buffer contribution stay. -/
def sweepHolds (s t : SvmState) : Bool :=
  t.readU64 (c + Crv.reserve) == s.readU64 (c + Crv.reserve) && amount t 5 == s.readU64 (c + Crv.reserve) &&
  amount t 7 == 8000000 && amount t 10 == amount s 10 + 5 + 4000000

#guard after (sweep arr prog sweeping) (sweepHolds sweeping)

/-- Broken: the whole escrow leaves. -/
def sweepAll (arr program : UInt64) : SolanaM Unit := do
  let c ← curveRecord (← Curve.acc arr 0) program
  sweepEscrow arr c (← Curve.acc arr 1) (← Curve.balance (← Curve.acc arr 1))

#guard after (sweepAll arr prog sweeping) fun t => !sweepHolds sweeping t

end PerpUpG0004.CurveChecks
