/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Checks on the theorems of LpHistory.lean. A pool that begins fresh goes through a history: a redemption that locks shares, a
  change that Core makes to the pool's portfolio, the settlement of their epoch, a payment of someone else into the release
  escrow, and the collection of the lot. Each instruction
  begins with the bytes that the one before left. The `#guard` lines execute the compiled Lean of the three instructions, one
  after the other, and evaluate the premises of the steps about marks, owners, lengths, keys and sums, and the conclusions:
  tests by evaluation, not proofs. The stand-ins for the called programs are those of the checks of the three instructions.
  That the premises about a stored history hold together is proved for a fresh pool and a payment into its escrow, with accounts
  read from bytes (`history_met`).
-/
import PerpUpG0004.LpHistory
import PerpUpG0004.LpCohortChecks
import PerpUpG0004.LpRequestChecks

set_option autoImplicit false

namespace PerpUpG0004.LpHistoryChecks

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0004.Wrapper PerpUpG0004.LpBank PerpUpG0004.LpHistory
open PerpUpG0004.LpCollected (role held unpaid)
open PerpUpG0004.CurveChecks 
  (Words arr prog base putKey putWords account programId programBytes tokenProgram userKey escrowKey derived)
open PerpUpG0004.LpCollectChecks (recordAddress)

/-! ### From one instruction to the next -/

/-- An account in a state. -/
abbrev Place := SvmState × UInt64

/-- Header and data of an account, read once. -/
def bytes (p : Place) : ByteArray :=
  ⟨((List.range (88 + (p.1.readU64 (p.2 + 80)).toNat)).map fun i => p.1.mem (p.2 + UInt64.ofNat i)).toArray⟩

/-- The state in which an instruction with these accounts begins: account `i` lies at `base i` with the bytes that it had in its
    state, zeros behind its data, and account 0 signs. Below the accounts everything is as in `rest`. -/
def lay (accounts : List Place) (rest : SvmState) : SvmState :=
  let stored := (accounts.map bytes).toArray
  let list := (List.range accounts.length).map fun i => (arr + 8 * UInt64.ofNat i, base (UInt64.ofNat i))
  let m : UInt64 → UInt8 := fun a =>
    if a < base 0 then rest.mem a
    else if a == base 0 + 1 then 1
    else match stored[((a - base 0) / 0x8000).toNat]? with
      | some b => (b[((a - base 0) % 0x8000).toNat]?).getD 0
      | none => 0
  let s := putWords { rest with mem := m } list
  { s with callerProgramId := programBytes, stackSp := 0x200004000, callerSlotOrigDataLens := fun y => some (s.readU64 (y + 80)) }

/-- The state after an accepted run; the entry if it was refused, which the `#guard`s would show. -/
def exit (r : SvmStep Unit) (s : SvmState) : SvmState :=
  match r with
  | .ok _ t => t
  | .err _ _ => s
def accepted (r : SvmStep Unit) : Bool :=
  match r with
  | .ok _ _ => true
  | .err _ _ => false

/-! ### What the steps ask for, evaluated -/

def ownedBy (k : Words) (p : Place) : Bool :=
  p.1.readU64 (p.2 + 40) == k.1 && p.1.readU64 (p.2 + 48) == k.2.1 && p.1.readU64 (p.2 + 56) == k.2.2.1 &&
    p.1.readU64 (p.2 + 64) == k.2.2.2
def marked (p : Place) : Bool :=
  ownedBy programId p && ((image p.1 p.2).word 0 == lotMagic || (image p.1 p.2).word 0 == epochEndMagic)
/-- The accounts at `x` and `y` have one key. -/
def sameKey (s : SvmState) (x y : UInt64) : Bool :=
  s.readU64 (x + 8) == s.readU64 (y + 8) && s.readU64 (x + 16) == s.readU64 (y + 16) && s.readU64 (x + 24) == s.readU64 (y + 24) &&
    s.readU64 (x + 32) == s.readU64 (y + 32)
/-- A token account by owner and length, whose authority is the key of the account at `pool`. -/
def isTill (p : Place) (pool : UInt64) : Bool :=
  ownedBy tokenProgram p && p.1.readU64 (p.2 + 80) == tokenSize && sameKey p.1 (p.2 + 88 + Tok.owner - 8) pool
def unmarked (s : SvmState) (js : List UInt64) : Bool := js.all fun j => !marked (s, base j)
def nameIs (s : SvmState) (x : UInt64) (k : Words) : Bool :=
  s.readU64 (x + 8) == k.1 && s.readU64 (x + 16) == k.2.1 && s.readU64 (x + 24) == k.2.2.1 && s.readU64 (x + 32) == k.2.2.2

/-- The key that the pool at `x` records for its release escrow is `k`. -/
def namesTill (s : SvmState) (x : UInt64) (k : Words) : Bool := nameIs s (x + 88 + Pool.releaseEscrow - 8) k

/-- It records `k` for none of its other accounts, which is the field `others` of `PoolOf`. -/
def namesOthers (s : SvmState) (x : UInt64) (k : Words) : Bool := recorded.all fun o => !nameIs s (x + 88 + o - 8) k

/-- `Mute` for a run of `n` accounts, for a pool of the key `p` and a release escrow of the key `k`: neither signs, and no request
    names the pool as its user. -/
def muteOf (s : SvmState) (n : Nat) (p k : Words) : Bool :=
  (List.range n).all fun i =>
    let a := role s arr (UInt64.ofNat i)
    (s.readU8 (a + 1) == 0 || !nameIs s a p && !nameIs s a k) &&
      (!ownedBy programId (s, a) || s.readU64 (a + 88) != requestMagic || !nameIs s (a + 88 + Req.user - 8) p)

/-- `Distinct`: `p` is neither the treasury's owner nor the vault, and `k` is neither the vault nor the DEX. -/
def distinctOf (p k : Words) : Bool :=
  p != (Policy.LP_TREASURY_OWNER_0, Policy.LP_TREASURY_OWNER_1, Policy.LP_TREASURY_OWNER_2, Policy.LP_TREASURY_OWNER_3) &&
    p != (VAULT_0, VAULT_1, VAULT_2, VAULT_3) && k != (VAULT_0, VAULT_1, VAULT_2, VAULT_3) && k != (DEX_0, DEX_1, DEX_2, DEX_3)

/-- The key of the account at `x`. -/
def keyOf (s : SvmState) (x : UInt64) : Words := (s.readU64 (x + 8), s.readU64 (x + 16), s.readU64 (x + 24), s.readU64 (x + 32))
/-- Both for the pool at `x`. -/
def mute (s : SvmState) (n : Nat) (x : UInt64) (k : Words) : Bool := muteOf s n (keyOf s x) k
def distinct (s : SvmState) (x : UInt64) (k : Words) : Bool := distinctOf (keyOf s x) k

/-- The search for the address succeeds. -/
def found (m : SolanaM Words) (s : SvmState) : Bool :=
  match m s with
  | .ok _ _ => true
  | .err _ _ => false

/-- Another pool than that of the runs, and its release escrow. No run is given an account of these keys. -/
def besideKey : Words := (0x5101, 1, 2, 3)
def besideTill : Words := (0x5102, 1, 2, 3)

/-- The premises of `Elsewhere`, for that pool, of a run of `n` accounts on the pool at `x`, and `Distinct`: the record at `x` names
    neither of the two keys, as its own release escrow or as another account. -/
def elsewhere (s : SvmState) (n : Nat) (x : UInt64) : Bool :=
  !nameIs s x besideKey && ((Pool.releaseEscrow :: recorded).all fun o =>
    !nameIs s (x + 88 + o - 8) besideKey && !nameIs s (x + 88 + o - 8) besideTill) &&
  muteOf s n besideKey besideTill && distinctOf besideKey besideTill

/-- The pool's three words, the unpaid amount last. -/
def books (p : Place) : UInt64 × UInt64 × UInt64 :=
  let a := image p.1 p.2
  (a.word Pool.lockedShares, a.word Pool.lockEpoch, a.word Pool.settledUnpaid)

/-! ### The history -/

/-- The pool before the first step: no locked share, epoch zero, nothing unpaid, an empty release escrow at `base 21`. The pool has
    no position, and an initial margin of 900 keeps money back from redemptions. -/
def first : SvmState :=
  let s := putWords (LpRequestChecks.asking 0) [(base 3 + 88 + Mkt.rewardAccrued, 0), (base 4 + 88 + Pfl.im, 900),
    (base 1 + 88 + Pool.lockedShares, 0), (base 1 + 88 + Pool.lockEpoch, 0), (base 1 + 88 + Pool.settledUnpaid, 0),
    (base 21 + 88 + tokenAmount, 0)]
  putKey s (base 1 + 88 + Pool.releaseEscrow) escrowKey

/-- The redemption of 200 shares. -/
def one := LpRequestChecks.ask 21 first
def t1 : SvmState := exit one first

/-- 178 shares stay behind, in the lot at `base 20`. Then `clear` and `mute` of `Redeeming`, `Distinct`, and `Still`, which now
    follows; and, which also follows, the release escrow is none of the nine accounts that the orders may write, and the pool
    still names it for none of its other accounts. Also the premises that the run has as a step of another pool's history. -/
def locks : Bool :=
  let lot := image t1 (base 20)
  books (first, base 1) == (0, 0, 0) && isTill (first, base 21) (base 1) && nameIs first (base 21) escrowKey &&
    namesTill first (base 1) escrowKey && namesOthers first (base 1) escrowKey && accepted one &&
  unmarked first [2, 3, 4, 7, 9, 18, 19] && unmarked t1 [2, 3, 4, 7, 9, 16, 17, 18, 19] &&
    mute first 21 (base 1) escrowKey && distinct first (base 1) escrowKey &&
    ([2, 3, 4, 7, 9, 16, 17, 18, 19].all fun j => !nameIs first (base j) escrowKey) &&
    namesTill t1 (base 1) escrowKey && namesOthers t1 (base 1) escrowKey && elsewhere first 21 (base 1) &&
  books (t1, base 1) == (178, 0, 0) && marked (t1, base 20) && lot.word Lot.epoch == 0 && lot.word Lot.start == 0 &&
    lot.word Lot.lock == 178 && !marked (t1, base 14)

/-- What Core does to its own accounts: the market is updated in slot 1,001, and the portfolio needs no initial margin any more. -/
def eased : SvmState := (t1.writeU64 (base 3 + 88 + Mkt.lastOracleSlot) 1001).writeU64 (base 4 + 88 + Pfl.im) 0

/-- The settlement. Its record, account 15, stands at the address of the epoch 0 and holds lamports but no data. -/
def second : SvmState :=
  let empty := LpCohortChecks.built
  let blank := putKey (account empty 15 0 (0, 0, 0, 0) (0, 0, 0, 0) 0) (base 15 + 8) (derived (recordAddress (base 1) 0) empty)
  let blank := blank.writeU64 (base 15 + 72) 1200000
  let s := lay ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 21].map (fun i => (eased, base i)) ++
    [(blank, base 15), (empty, base 16)]) { eased with cpiHandler := LpCohortChecks.programs }
  (putKey s LpCohortChecks.program programId).writeU64 (LpCohortChecks.data + 1) 1200000
def two := LpCohortChecks.settle second
def t2 : SvmState := exit two second

/-- The 178 shares, of 878, are paid 1,000 of the equity of 4,936. The second line: the step before was Core's alone; `clear`,
    `till`, `made` and `fits` of `Settling`, and `Still`, which follows. The accounts stand at different places (`apart`). The
    first lines are the premises of `Another.settled`: the record of the epoch 0 stands at the address of this pool, and the
    other pool has another address for the same epoch. Both searches succeed. -/
def settles : Bool :=
  let record := image t2 (base 15)
  accepted two && elsewhere second 17 (base 1) && ownedBy tokenProgram (second, base 14) && namesTill second (base 1)
    (keyOf second (base 14)) && books (second, base 1) == (178, 0, 0) &&
    found (recordAddress (base 1) 0) second && derived (recordAddress (base 1) 0) second == keyOf second (base 15) &&
    found (recordAddress (base 1) 0) (putKey second (base 1 + 8) besideKey) &&
    derived (recordAddress (base 1) 0) (putKey second (base 1 + 8) besideKey) != keyOf second (base 15) &&
  !ownedBy programId (t1, base 3) && !ownedBy programId (t1, base 4) && unmarked second [0, 3, 4, 7, 9] &&
    unmarked t2 [0, 3, 4, 7, 9, 14] && isTill (t2, base 14) (base 1) && ownedBy programId (t2, base 15) &&
    record.size == epochEndSize &&
    decide ((held second (base 14)).toNat + (LpCohortSettled.setAside t2 (role second arr)).toNat < 2 ^ 64) &&
  books (t2, base 1) == (0, 1, 1000) && held t2 (base 14) == 1000 && marked (t2, base 15) && record.word End.epoch == 0 &&
    record.word End.shares == 178 && record.word End.payment == 1000

/-- Someone else pays 5 into the release escrow. -/
def donated : SvmState := t2.writeU64 (base 14 + 88 + tokenAmount) (held t2 (base 14) + 5)

/-- The collection by the holder, whose account signs. The lot has the bytes that the redemption left. -/
def third : SvmState :=
  lay [(t1, base 15), (donated, base 1), (t1, base 20), (donated, base 15), (donated, base 14), (t1, base 16), (donated, base 10),
    (donated, base 11)] { donated with cpiHandler := LpRedeemChecks.programs }
def three := collectLocked arr prog third
def t3 : SvmState := exit three third

/-- The premises of `Another.collected` are among it. Before the collection the lot's part, the unpaid amount and the balance
    are 1,000, 1,000 and 1,005 (`history_covered`), and afterwards nothing is unpaid and the 5 are left. The last line: `till`
    of `Collecting`, `Still`, which follows, and the lot is closed. -/
def collects : Bool :=
  partOf (image third (base 2)) (image third (base 3)) == 1000 && books (third, base 1) == (0, 1, 1000) &&
    held third (base 4) == 1005 &&
  accepted three && elsewhere third 8 (base 1) && ownedBy tokenProgram (third, base 4) &&
    books (t3, base 1) == (0, 1, 0) && held t3 (base 4) == 5 && marked (t3, base 3) &&
  unmarked t3 [4, 5] && isTill (t3, base 4) (base 1) && !marked (t3, base 2)

/- One line for all, so that each instruction runs once. -/
#guard locks && settles && collects

/-! ### A stored history (proved) -/

def wrapperKey : Pubkey := ⟨1, 0, 0, 0⟩
def poolKey : Pubkey := ⟨2, 0, 0, 0⟩
def tillKey : Pubkey := ⟨3, 0, 0, 0⟩

/-- Memory of zeros. -/
def blank : SvmState := { mem := fun _ => 0, cpiHandler := LpRedeemChecks.programs }

/-- The words of a new pool: its owner, its length, its mark, the key of its release escrow, the first word of the keys of its other
    accounts, and the three numbers. -/
def poolWords : List (UInt64 × UInt64) :=
  [(base 1 + 40, 1), (base 1 + 48, 0), (base 1 + 56, 0), (base 1 + 64, 0), (base 1 + 80, poolSize), (base 1 + 88, poolMagic),
    (base 1 + 88 + Pool.releaseEscrow, 3), (base 1 + 88 + (Pool.releaseEscrow + 8), 0),
    (base 1 + 88 + (Pool.releaseEscrow + 16), 0), (base 1 + 88 + (Pool.releaseEscrow + 24), 0),
    (base 1 + 88 + Pool.shareMint, 4), (base 1 + 88 + Pool.market, 5), (base 1 + 88 + Pool.portfolio, 6),
    (base 1 + 88 + Pool.feeEscrow, 7), (base 1 + 88 + Pool.depositEscrow, 8), (base 1 + 88 + Pool.shareEscrow, 9),
    (base 1 + 88 + Pool.lockedShares, 0), (base 1 + 88 + Pool.lockEpoch, 0), (base 1 + 88 + Pool.settledUnpaid, 0)]

/-- Owner, length and authority of its release escrow: the authority is the pool. -/
def tillWords : List (UInt64 × UInt64) :=
  [(base 2 + 40, TOKEN_PROGRAM_0), (base 2 + 48, TOKEN_PROGRAM_1), (base 2 + 56, TOKEN_PROGRAM_2),
    (base 2 + 64, TOKEN_PROGRAM_3), (base 2 + 80, tokenSize), (base 2 + 88 + Tok.owner, 2),
    (base 2 + 88 + (Tok.owner + 8), 0), (base 2 + 88 + (Tok.owner + 16), 0), (base 2 + 88 + (Tok.owner + 24), 0)]

/-- The bytes of the two accounts, in one memory. A payment writes the balance of the escrow and nothing else. -/
def memory (balance : UInt64) : SvmState :=
  (GraduationProofs.put blank (poolWords ++ tillWords)).writeU64 (base 2 + 88 + tokenAmount) balance

/-- A new pool, its release escrow with this balance, and no other account. Both are the images of their bytes, so that words
    that overlap agree. -/
def bank (balance : UInt64) : Bank := fun k =>
  if k = poolKey then image (memory balance) (base 1)
  else if k = tillKey then image (memory balance) (base 2)
  else ⟨⟨0, 0, 0, 0⟩, 0, fun _ => 0⟩

/-- A word in front of the balance is the one that was written there last. -/
theorem reads {balance q x : UInt64} (h : GraduationProofs.seen q (poolWords ++ tillWords) none = some x)
    (low : q.toNat + 8 ≤ (base 2 + 88 + tokenAmount).toNat) : (memory balance).readU64 q = x := by
  have top : (base 2 + 88 + tokenAmount).toNat + 8 < 2 ^ 64 := by decide
  exact ((PerpUpG0003.Steps.wrote64 _ top).r64 (by omega) (by omega)).trans
    (GraduationProofs.word h (by omega) (by decide +kernel))

/-- The balance does not change the pool, whatever word of it is read. -/
theorem pool_same (a b : UInt64) : image (memory a) (base 1) = image (memory b) (base 1) := by
  have size (c : UInt64) : (memory c).readU64 (base 1 + 80) = poolSize := reads (by decide +kernel) (by decide)
  have front {o : UInt64} (l : o.toNat + 8 ≤ poolSize.toNat) (c : UInt64) :
      (memory c).readU64 (base 1 + 88 + o) = (GraduationProofs.put blank (poolWords ++ tillWords)).readU64 (base 1 + 88 + o) := by
    have top : (base 2 + 88 + tokenAmount).toNat = 0x400010000 + 152 := by decide
    have n : (base 1 + 88).toNat = 0x400008000 + 88 := by decide
    have z : poolSize.toNat = 640 := rfl
    have e : (base 1 + 88 + o).toNat = 0x400008000 + 88 + o.toNat := by rw [UInt64.toNat_add, n]; omega
    exact (PerpUpG0003.Steps.wrote64 _ (by omega)).r64 (by omega) (by omega)
  have name (c : UInt64) : readPubkey (memory c) (base 1 + 40) = wrapperKey := by
    unfold readPubkey wrapperKey
    rw [reads (x := 1) (by decide +kernel) (by decide), reads (x := 0) (by decide +kernel) (by decide),
      reads (x := 0) (by decide +kernel) (by decide), reads (x := 0) (by decide +kernel) (by decide)]
  unfold image
  rw [name a, name b, size a, size b]
  congr 1
  funext o
  split
  · rename_i l; rw [front l.1 a, front l.1 b]
  · rfl

theorem pool_is (balance : UInt64) : PoolOf wrapperKey tillKey (bank balance poolKey) := by
  have size : (memory balance).readU64 (base 1 + 80) = poolSize := reads (by decide +kernel) (by decide)
  show PoolOf wrapperKey tillKey (image (memory balance) (base 1))
  refine ⟨?_, size, ?_, ?_, fun o m e => ?_⟩
  · show readPubkey (memory balance) (base 1 + 40) = wrapperKey
    unfold readPubkey wrapperKey
    rw [reads (x := 1) (by decide +kernel) (by decide), reads (x := 0) (by decide +kernel) (by decide),
      reads (x := 0) (by decide +kernel) (by decide), reads (x := 0) (by decide +kernel) (by decide)]
  · rw [image_mark size (by decide)]; exact reads (by decide +kernel) (by decide)
  · unfold Stored.name tillKey
    rw [image_word size (by decide) (by decide), image_word size (by decide) (by decide),
      image_word size (by decide) (by decide), image_word size (by decide) (by decide),
      reads (x := 3) (by decide +kernel) (by decide), reads (x := 0) (by decide +kernel) (by decide),
      reads (x := 0) (by decide +kernel) (by decide), reads (x := 0) (by decide +kernel) (by decide)]
  · have low := recorded_low m
    have z : poolSize.toNat = 640 := rfl
    have q := (image_word size (o := o) (by omega) (by omega)).symm.trans (congrArg Pubkey.w0 e)
    simp only [recorded, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd ((reads (x := 4) (by decide +kernel) (by decide)).symm.trans q) (by decide)
    · exact absurd ((reads (x := 5) (by decide +kernel) (by decide)).symm.trans q) (by decide)
    · exact absurd ((reads (x := 6) (by decide +kernel) (by decide)).symm.trans q) (by decide)
    · exact absurd ((reads (x := 7) (by decide +kernel) (by decide)).symm.trans q) (by decide)
    · exact absurd ((reads (x := 8) (by decide +kernel) (by decide)).symm.trans q) (by decide)
    · exact absurd ((reads (x := 9) (by decide +kernel) (by decide)).symm.trans q) (by decide)

/-- The three numbers of the pool are zero. -/
theorem pool_zero {balance o : UInt64} (l : o.toNat + 8 ≤ poolSize.toNat) (l' : o.toNat ≤ 4096)
    (h : GraduationProofs.seen (base 1 + 88 + o) (poolWords ++ tillWords) none = some 0)
    (low : (base 1 + 88 + o).toNat + 8 ≤ (base 2 + 88 + tokenAmount).toNat) : (bank balance poolKey).word o = 0 := by
  show (image (memory balance) (base 1)).word o = 0
  rw [image_word (reads (x := poolSize) (by decide +kernel) (by decide)) l l']
  exact reads h low

theorem till_is (balance : UInt64) : Till poolKey (bank balance tillKey) ∧ amount (bank balance tillKey) = balance := by
  have size : (memory balance).readU64 (base 2 + 80) = tokenSize := reads (by decide +kernel) (by decide)
  show Till poolKey (image (memory balance) (base 2)) ∧ amount (image (memory balance) (base 2)) = balance
  refine ⟨⟨?_, size, ?_⟩, ?_⟩
  · show readPubkey (memory balance) (base 2 + 40) = LpSteps.tokenProgram
    unfold readPubkey LpSteps.tokenProgram
    rw [reads (x := TOKEN_PROGRAM_0) (by decide +kernel) (by decide), reads (x := TOKEN_PROGRAM_1) (by decide +kernel) (by decide),
      reads (x := TOKEN_PROGRAM_2) (by decide +kernel) (by decide), reads (x := TOKEN_PROGRAM_3) (by decide +kernel) (by decide)]
  · unfold Stored.name poolKey
    rw [image_word size (by decide) (by decide), image_word size (by decide) (by decide),
      image_word size (by decide) (by decide), image_word size (by decide) (by decide),
      reads (x := 2) (by decide +kernel) (by decide), reads (x := 0) (by decide +kernel) (by decide),
      reads (x := 0) (by decide +kernel) (by decide), reads (x := 0) (by decide +kernel) (by decide)]
  · unfold amount
    rw [image_word size (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same ..

theorem owned_is {balance : UInt64} {k : Pubkey} (h : (bank balance k).owner = wrapperKey) : k = poolKey := by
  by_cases p : k = poolKey
  · exact p
  by_cases q : k = tillKey
  · subst q
    rw [(till_is balance).1.owner] at h
    exact absurd h (by decide)
  · unfold bank at h
    rw [ite_eq_right p, ite_eq_right q] at h
    exact absurd h (by decide)

theorem bank_unmarked (balance : UInt64) (k : Pubkey) : ¬ Marked wrapperKey (bank balance k) := fun m => by
  obtain rfl := owned_is m.1
  exact (pool_is balance).unmarked m

/-- The pool and its release escrow are none of the constants of the program. -/
theorem distinct_is : Distinct poolKey tillKey := ⟨by decide, by decide, by decide, by decide⟩

/-- The premises of the theorems about histories hold together, for accounts read from bytes: a fresh pool, and a history of one
    step in which its escrow gets 5. The step is one of another program; none of the three instructions runs in it. -/
theorem history_met : wrapperKey ≠ LpSteps.tokenProgram ∧ Distinct poolKey tillKey ∧ Fresh wrapperKey poolKey tillKey (bank 0) ∧
    History wrapperKey poolKey tillKey (bank 0) (bank 5) ∧
    amount (bank 5 tillKey) = 5 := by
  have same : bank 5 poolKey = bank 0 poolKey := pool_same 5 0
  refine ⟨by decide, distinct_is, ⟨pool_is 0, pool_zero (by decide) (by decide) (by decide +kernel) (by decide),
    pool_zero (by decide) (by decide) (by decide +kernel) (by decide),
    pool_zero (by decide) (by decide) (by decide +kernel) (by decide), (till_is 0).1,
    fun k l => bank_unmarked 0 k l.marked, fun n k _ r => bank_unmarked 0 k r.marked⟩,
    .step (.refl _) (.foreign ⟨fun k h => ?_, fun k n h => absurd ?_ n, (till_is 5).1, ?_⟩), (till_is 5).2⟩
  · obtain rfl := owned_is h; exact same
  · obtain rfl := owned_is h; exact (pool_is 0).owner
  · rw [(till_is 0).2, (till_is 5).2]; decide

/-! ### Two stored pools (proved) -/

def otherKey : Pubkey := ⟨10, 0, 0, 0⟩

/-- The words of a second pool: the same program, and the first words of the keys of its seven accounts are 11 to 17. -/
def otherWords : List (UInt64 × UInt64) :=
  [(base 1 + 40, 1), (base 1 + 48, 0), (base 1 + 56, 0), (base 1 + 64, 0), (base 1 + 80, poolSize), (base 1 + 88, poolMagic),
    (base 1 + 88 + Pool.releaseEscrow, 11), (base 1 + 88 + Pool.shareMint, 12), (base 1 + 88 + Pool.market, 13),
    (base 1 + 88 + Pool.portfolio, 14), (base 1 + 88 + Pool.feeEscrow, 15), (base 1 + 88 + Pool.depositEscrow, 16),
    (base 1 + 88 + Pool.shareEscrow, 17)]

/-- The pool and the release escrow from above, and the second pool. -/
def both : Bank := fun k => if k = otherKey then image (GraduationProofs.put blank otherWords) (base 1) else bank 0 k

/-- `Elsewhere` holds together with what the history knows of its pool: both pools are stored as pools of the Wrapper, and the
    record of the second names neither the first nor its release escrow. The accounts of the instruction are blank. -/
theorem elsewhere_met : PoolOf wrapperKey tillKey (both poolKey) ∧ Till poolKey (both tillKey) ∧
    (both otherKey).owner = wrapperKey ∧ (both otherKey).size = poolSize ∧ (both otherKey).word 0 = poolMagic ∧
    Elsewhere poolKey tillKey otherKey both blank arr prog 21 := by
  have old {k : Pubkey} (h : k ≠ otherKey) : both k = bank 0 k := ite_eq_right h
  have now : both otherKey = image (GraduationProofs.put blank otherWords) (base 1) := ite_eq_left rfl
  have reads {q x : UInt64} (h : GraduationProofs.seen q otherWords none = some x) (l : q.toNat + 8 ≤ 2 ^ 64) :
      (GraduationProofs.put blank otherWords).readU64 q = x := GraduationProofs.word h l (by decide +kernel)
  have size : (GraduationProofs.put blank otherWords).readU64 (base 1 + 80) = poolSize := reads (by decide +kernel) (by decide)
  refine ⟨old (k := poolKey) (by decide) ▸ pool_is 0, old (k := tillKey) (by decide) ▸ (till_is 0).1, ?_, ?_, ?_, by decide,
    fun o m => ?_, fun k _ => ⟨fun h => absurd rfl h, fun _ h => ?_⟩⟩
  · rw [now]
    show readPubkey _ (base 1 + 40) = wrapperKey
    unfold readPubkey wrapperKey
    rw [reads (x := 1) (by decide +kernel) (by decide), reads (x := 0) (by decide +kernel) (by decide),
      reads (x := 0) (by decide +kernel) (by decide), reads (x := 0) (by decide +kernel) (by decide)]
  · rw [now]; exact size
  · rw [now, image_mark size (by decide)]; exact reads (by decide +kernel) (by decide)
  · have first (x : UInt64) (h : GraduationProofs.seen (base 1 + 88 + o) otherWords none = some x)
        (low : o.toNat + 8 ≤ poolSize.toNat ∧ o.toNat ≤ 4096 ∧ (base 1 + 88 + o).toNat + 8 ≤ 2 ^ 64) (a : x ≠ 2) (b : x ≠ 3) :
        (both otherKey).name o ≠ poolKey ∧ (both otherKey).name o ≠ tillKey := by
      have w : ((both otherKey).name o).w0 = x := by
        rw [now]; exact (image_word size low.1 low.2.1).trans (reads h low.2.2)
      exact ⟨fun e => a (w.symm.trans (congrArg Pubkey.w0 e)), fun e => b (w.symm.trans (congrArg Pubkey.w0 e))⟩
    simp only [recorded, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact first 11 (by decide +kernel) (by decide) (by decide) (by decide)
    · exact first 12 (by decide +kernel) (by decide) (by decide) (by decide)
    · exact first 13 (by decide +kernel) (by decide) (by decide) (by decide)
    · exact first 14 (by decide +kernel) (by decide) (by decide) (by decide)
    · exact first 15 (by decide +kernel) (by decide) (by decide) (by decide)
    · exact first 16 (by decide +kernel) (by decide) (by decide) (by decide)
    · exact first 17 (by decide +kernel) (by decide) (by decide) (by decide)
  · have zero (p : UInt64) : blank.readU64 p = 0 := by simp [blank, SvmState.readU64, SvmState.readU32]
    exact absurd ((zero _).symm.trans h) (by decide)

end PerpUpG0004.LpHistoryChecks
