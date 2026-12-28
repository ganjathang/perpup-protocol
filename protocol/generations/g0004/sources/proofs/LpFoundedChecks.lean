/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Checks on the step of the history for `Graduate` and `ReserveMarket` (LpFounded.lean, `Step.founded`) and for `Identity`
  (`Step.answered`). A market is reserved and its pool founded, one after the other and in states built from bytes, while another
  pool with locked shares and an unpaid amount is there with its release escrow. The `#guard` lines evaluate that both runs are
  accepted, the premises of the step about marks, keys and lengths, and what the step concludes: tests by evaluation, not proofs.
  That the premises of the step about the entry state hold together, apart from the run itself, is proved in a state of other bytes
  (`founding_met`), and for `Identity` with an accepted run (`answering_met`). The stand-ins for the called programs are below.
-/
import PerpUpG0004.LpHistoryChecks

set_option autoImplicit false

namespace PerpUpG0004.LpFoundedChecks

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0004.Wrapper PerpUpG0004.LpBank PerpUpG0004.LpHistory PerpUpG0004.LpHistoryChecks
open PerpUpG0004.LpCollected (role held)
open PerpUpG0003 (Payment.Input)
open PerpUpG0003.Steps
open PerpUpG0004.EntryProofs (unborn Laid listed_row)
open PerpUpG0004.ReservationProofs (Ten)
open PerpUpG0004.CallFrame (Spaced Lengths roomOf)
open PerpUpG0004.GraduationMoney (rows empty still still_keeps still_record row_account row_apart row_beside)
open PerpUpG0004.CurveChecks
  (Words arr data prog base word putKey putWords account holding tokenProgram quoteMint programId userKey escrowKey mintKey derived)
open PerpUpG0004.LpCollectChecks (read)
open PerpUpG0004.LpFeeChecks (adding coreProgram dexKey)
open PerpUpG0004.LpCohortChecks (vaultKey)

/-! ### Stand-ins for the called programs -/

/-- The words added for one call. The System program creates; the Token program initializes an account (18) and closes one (9); the
    Curve pays the two receivers from its escrows; the Adapter takes the price (2) and gives it to the market (1); Core sets up the
    market (2) and the portfolio (5), binds the matcher (22), and moves the two deposits (24, 6). The rest is accepted and writes
    nothing. -/
def acts (m : UInt64 → UInt8) (inv : CpiInvocation) : List (UInt64 × UInt64) :=
  let at' (i : UInt64) := word m (inv.metasPtr + 16 * i) - 8
  let op := m inv.dataPtr
  let program := word m inv.progKeyPtr
  let set (p v : UInt64) := (p, v - word m p)
  let key (p q : UInt64) := [(0 : UInt64), 8, 16, 24].map fun o => set (p + o) (word m (q + o))
  let move (i j x : UInt64) := [(at' i + 88 + tokenAmount, 0 - x), (at' j + 88 + tokenAmount, x)]
  let amount := word m (inv.dataPtr + 1)
  if program == 0 then LpCohortChecks.acts m inv
  else if program == TOKEN_PROGRAM_0 then
    if op == 18 then key (at' 0 + 88) (at' 1 + 8) ++ key (at' 0 + 120) (inv.dataPtr + 1) ++ [(at' 0 + 88 + 108, 1)]
    else [set (at' 0 + 72) 0, (at' 1 + 72, word m (at' 0 + 72)), set (at' 0 + 80) 0] ++ key (at' 0 + 40) (at' 0 + 88 + 600) ++
      (inv.infos.take 1).map fun i => set (i.infoPtr + 16) 0
  else if program == CURVE_PROGRAM_0 then
    move 4 7 (word m (at' 0 + 88 + Crv.capitalPaid)) ++ move 5 8 (word m (at' 0 + 88 + Crv.bufferPaid))
  else if program == ADAPTER_PROGRAM_0 then
    if op == 2 then [(at' 0 + 96, word m (at' 1 + 88 + Price.price))]
    else if op == 1 then [set (at' 1 + 88 + Mkt.markPrice) (word m (at' 0 + 96))]
    else [(at' 0 + 88, 1)]
  else if program == CORE_PROGRAM_0 then
    if op == 2 then [(at' 1 + 88, marketMagic.toUInt64), (at' 1 + 88 + Mkt.marketId, 9),
      (at' 1 + 88 + Mkt.lastOracleSlot, inv.slot),
      (at' 1 + 88 + Mkt.maxOi, word m (inv.dataPtr + 41))] ++ key (at' 1 + 88 + Mkt.dex) (at' 0 + 8) ++
      key (at' 1 + 88 + Mkt.rewardRecipient) (inv.dataPtr + 81)
    else if op == 5 then key (at' 1 + 88 + Pfl.owner) (at' 2 + 8)
    else if op == 22 then key (at' 0 + 88 + Pfl.matcher) (at' 2 + 8)
    else (at' 1 + 88 + (if op == 24 then Mkt.buffer else Pfl.capital), amount) :: move 3 5 amount
  else []

def programs : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8) := adding acts

/-! ### The accounts: those of `Graduate` by their position there, two of `ReserveMarket` that are the same, and an existing pool -/

/-- The canonical address of `[tag, key]` or, with a length, `[tag, key, extra]`, and its bump in the first word of a second key. -/
def find (tag : UInt32) (key extra len program : UInt64) : SolanaM (Words × UInt8) := do
  let s ← stackAlloc searchBlock
  storeU32 s 0 tag
  part (s + 16) 0 s 4
  part (s + 16) 1 key 32
  part (s + 16) 2 extra len
  let _ ← sysTryFindProgramAddress (s + 16) (if len == 0 then 2 else 3) program (s + 80) (s + 112)
  return (← read (s + 80), ← loadU8 s 112)

/-- Writes an unused account at `i` with the address that `find` gives, and the bump at this place of the instruction's data. -/
def addressed (s : SvmState) (i : UInt64) (bump : UInt64) (m : SolanaM (Words × UInt8)) : SvmState :=
  match m s with
  | .ok (k, b) _ => ((account s i 0 k (0, 0, 0, 0) 0).writeU8 (data + bump) b).writeU64 (base i + 72) 0
  | .err _ _ => s

def adapterProgram : Words := (ADAPTER_PROGRAM_0, ADAPTER_PROGRAM_1, ADAPTER_PROGRAM_2, ADAPTER_PROGRAM_3)
def matcherProgram : Words := (MATCHER_PROGRAM_0, MATCHER_PROGRAM_1, MATCHER_PROGRAM_2, MATCHER_PROGRAM_3)
def curveProgram : Words := (CURVE_PROGRAM_0, CURVE_PROGRAM_1, CURVE_PROGRAM_2, CURVE_PROGRAM_3)
def feedProgram : Words := (FEED_PROGRAM_0, FEED_PROGRAM_1, FEED_PROGRAM_2, FEED_PROGRAM_3)
def named (n : UInt64) : Words := (n, 5, 6, 7)

/-- The accounts that are there before: the payer, the programs, a full curve with its escrows, and a price. The data of
    `Graduate` has rent terms and the number 3 of the reservation. -/
def given : SvmState :=
  let bytes (k : Words) := [k.1, k.2.1, k.2.2.1, k.2.2.2].flatMap CurveChecks.leBytes
  let linked := [coreProgram, curveProgram, adapterProgram].map bytes
  let s : SvmState := { mem := fun _ => 0, cpiHandler := programs, linkedCalleeProgs := linked, slot := 1000 }
  let s := putKey s prog programId
  let none' : Words := (0, 0, 0, 0)
  let s := account s 0 1 userKey none' 0
  let s := [(2, none'), (3, tokenProgram), (4, coreProgram), (5, adapterProgram), (6, matcherProgram), (10, dexKey), (20, named 20),
    (23, curveProgram), (28, named 28), (29, named 29)].foldl (fun s (i, k) => account s i 0 k none' 0) s
  let s := account (account s 7 0 quoteMint tokenProgram 82) 9 0 (named 9) tokenProgram 82
  let s := holding s 11 vaultKey quoteMint (named 1) 70
  let s := holding (holding s 25 (named 25) quoteMint (named 24) 1000000000) 26 (named 26) quoteMint (named 24) 60000000
  let s := account (account s 24 0 (named 24) curveProgram curveSize) 27 0 (named 27) (named 2) releaseSize
  let s := account s 18 0 (named 18) feedProgram priceSize
  let c := base 24 + 88
  let p := base 18 + 88
  let s := putKey (putKey (putKey s (c + Crv.mint) mintKey) (c + Crv.shareMint) (named 9)) (c + Crv.release) (named 27)
  let s := putKey (putKey s (base 27 + 88 + releaseWrapper) programId) (p + Price.feedId) mintKey
  let s := putWords s [(c, curveMagic), (c + Crv.capitalPaid, 1000000000), (c + Crv.bufferPaid, 50000000), (p, priceMagic),
    (p + Price.price, 50000000), (p + Price.signedSlot, 990), (p + Price.depthA, 1000000000000), (p + Price.depthB, 1000000000000),
    (data + 9, 5000), (data + 17, 10), (data + 25, 3)]
  -- the address of the curve, from its offer
  let s := putKey s (c + Curve.Crv.offer) mintKey
  let (curve, bump) := match find Curve.curveTag (c + Curve.Crv.offer) (c + Crv.epoch) 2 (base 23 + 8) s with
    | .ok a _ => a
    | .err _ _ => ((0, 0, 0, 0), 0)
  let s := putKey (s.writeU8 (c + Curve.Crv.bump) bump) (base 24 + 8) curve
  -- the addresses of the pool and of what belongs to it
  let s := addressed s 1 33 (find poolTag (base 24 + 8) (c + Crv.epoch) 2 prog)
  let own (s : SvmState) (i bump : UInt64) (tag : UInt32) := addressed s i bump (find tag (base 1 + 8) 0 0 prog)
  let s := own s 8 34 reserveTag
  let s := addressed s 12 35 (find marketTag (base 1 + 8) (data + 25) 8 prog)
  let s := addressed s 14 36 (find adapterTag (base 1 + 8) (data + 25) 8 prog)
  let s := addressed s 13 37 (find oracleTag (base 14 + 8) 0 0 (base 5 + 8))
  let s := own s 19 44 feeEscrowTag
  let s := own s 15 39 portfolioTag
  let s := addressed s 16 40 (find matcherTag (base 1 + 8) (base 2 + 72 + 88) 4 prog)
  let s := own s 21 41 depositEscrowTag
  let s := own s 22 42 shareEscrowTag
  let s := own s 17 43 releaseEscrowTag
  match find rewardTag (base 1 + 8) 0 0 prog s with
  | .ok (_, b) _ => s.writeU8 (data + 38) b
  | .err _ _ => s

/-- The pool that is there already, with 100 locked shares in the epoch 7 and 500 unpaid. Its release escrow has 600. -/
def old : SvmState := putKey (LpRequestChecks.asking 1) (base 1 + 88 + Pool.releaseEscrow) escrowKey

/-! ### The same run, faster

    In the model every byte written is one more function around the memory, so a long run reads slower and slower. `rest` reads the
    accounts, the lists and the first 256 bytes of the stack once into arrays. It changes nothing (`rest_is`), and `Graduate` with
    it between the calls is `Graduate` (`quick_is`). -/

/-- The state with `n` bytes from `p` on read once. -/
def once (s : SvmState) (p : UInt64) (n : Nat) : SvmState :=
  let b := Array.ofFn fun i : Fin n => s.mem (p + UInt64.ofNat i.val)
  { s with mem := fun a => if h : (a - p).toNat < b.size then b[(a - p).toNat] else s.mem a }

theorem once_is (s : SvmState) (p : UInt64) (n : Nat) : once s p n = s := by
  have e : (once s p n).mem = s.mem := by
    funext a
    unfold once
    dsimp only
    split
    · rw [Array.getElem_ofFn]
      congr 1
      rw [UInt64.ofNat_toNat, UInt64.add_comm, UInt64.sub_add_cancel]
    · rfl
  show { s with mem := (once s p n).mem } = s
  rw [e]

def rest : SolanaM Unit := fun s =>
  let accounts := (List.range 32).map fun i =>
    let x := base (UInt64.ofNat i)
    (x, 88 + min (s.readU64 (x + 80)).toNat 656)
  .ok () (((arr, 256) :: (data, 64) :: (prog, 32) :: (0x200003f00, 256) :: accounts).foldl (fun s (p, n) => once s p n) s)

theorem rest_is : rest = pure () := by
  funext s
  have all (l : List (UInt64 × Nat)) : ∀ s : SvmState, l.foldl (fun s (p, n) => once s p n) s = s := by
    induction l with
    | nil => exact fun _ => rfl
    | cons w l ih => exact fun s => (ih _).trans (once_is s w.1 w.2)
  exact congrArg (SvmStep.ok ()) (all _ s)

def quickAccounts (ctx : UInt64) : SolanaM Unit := do
  let arr ← loadU64 ctx Ctx.list
  let quote ← acc arr 7
  createPool ctx (← acc arr 1)
  rest
  createAdapter ctx (← acc arr 14)
  rest
  createPortfolio ctx (← acc arr 15)
  rest
  createMatcher ctx (← acc arr 16)
  rest
  createToken ctx (← acc arr 8) quote reserveTag Bump.reserve
  rest
  createToken ctx (← acc arr 21) quote depositEscrowTag Bump.depositEscrow
  rest
  createToken ctx (← acc arr 22) (← acc arr 9) shareEscrowTag Bump.shareEscrow
  rest
  createToken ctx (← acc arr 17) quote releaseEscrowTag Bump.releaseEscrow
  rest
  createToken ctx (← acc arr 19) quote feeEscrowTag Bump.feeEscrow

def quickMarket (ctx arr values : UInt64) : SolanaM Unit := do
  let c ← loadU64 ctx Ctx.curve
  callInitAdapter ctx arr
  callRecord arr
  callCrank arr
  rest
  callHandover ctx arr
  rest
  checkReceived arr c
  deriveCapacity c values
  storeU64 values Val.buffer (← loadU64 (← dataAt arr 12) Mkt.buffer)
  storeU64 values Val.vault (← balance (← acc arr 11))
  callDeposit ctx (← acc arr 12) (← acc arr 19) 24 (← loadU64 c Crv.bufferPaid)
  rest
  callInitPortfolio ctx arr
  rest
  callDeposit ctx (← acc arr 15) (← acc arr 8) 6 (← loadU64 c Crv.capitalPaid)
  rest
  callInitMatcher ctx arr values
  callBindMatcher ctx arr

def quick (arr data program : UInt64) : SolanaM Unit := do
  let ctx ← stackAlloc Ctx.block
  let values ← stackAlloc Val.block
  let clock ← stackAlloc 40
  let rc ← sysGetClock clock
  SolanaM.require (rc == 0) rc
  storeU64 ctx Ctx.list arr
  storeU64 ctx Ctx.data data
  storeU64 ctx Ctx.program program
  checkFixed arr
  let c ← curveRecord arr
  storeU64 ctx Ctx.curve c
  checkRelease arr c program
  checkAddresses ctx
  rest
  checkReservation ctx arr clock
  readEvidence arr c clock values
  checkReservedCeiling arr values
  checkFundings arr data
  quickAccounts ctx
  rest
  quickMarket ctx arr values
  rest
  checkDeposited ctx arr values
  closeReceiver ctx arr
  writePool ctx arr values clock
  rest

theorem quick_is (arr data program : UInt64) : quick arr data program = graduate arr data program := by
  have a (ctx : UInt64) : quickAccounts ctx = createAccounts ctx := by
    unfold quickAccounts createAccounts
    simp only [rest_is, pure_bind]
  have b (ctx arr values : UInt64) : quickMarket ctx arr values = openMarket ctx arr values := by
    unfold quickMarket openMarket
    simp only [rest_is, pure_bind]
  unfold quick graduate
  simp only [rest_is, pure_bind, a, b, bind_pure_unit]

/-! ### What the runs are asked -/

/-- Owner, length and data of the account at `x` are the same in both states. -/
def kept (s t : SvmState) (x : UInt64) : Bool :=
  (List.range (88 + (s.readU64 (x + 80)).toNat)).all fun i => i < 40 || (72 ≤ i && i < 80) ||
    s.mem (x + UInt64.ofNat i) == t.mem (x + UInt64.ofNat i)

/-- The premises of `Founding` and its conclusions, for a run with the accounts at `base 0` to `base (n - 1)`; the old pool and its
    release escrow are the two accounts behind them. -/
def founds (r : SvmStep Unit) (s : SvmState) (n : Nat) (own bound js created : List UInt64) : Bool :=
  let t := exit r s
  let all := (List.range n).map UInt64.ofNat
  let pool := base (UInt64.ofNat n)
  let till := base (UInt64.ofNat n + 1)
  accepted r && s.stackSp.toNat ≥ 120000 &&
  (all.all fun i => role s arr i == base i && decide ((s.readU64 (base i + 80)).toNat ≤ 10240) &&
    s.callerSlotOrigDataLens (base i) == some (s.readU64 (base i + 80))) &&
  (all.all fun i => all.all fun j => i == j || !sameKey s (base i) (base j)) &&
  isTill (s, till) pool && nameIs s till escrowKey && namesTill s pool escrowKey && namesOthers s pool escrowKey &&
    mute s n pool escrowKey && distinct s pool escrowKey && ownedBy programId (s, pool) &&
    s.readU64 (pool + 80) == poolSize && s.readU64 (pool + 88) == poolMagic &&
    books (s, pool) == (100, 7, 500) && held s till == 600 &&
  (bound.all fun j => !sameKey s pool (base j) && !sameKey s till (base j) && !marked (s, base j)) &&
  (js.all fun j => !marked (t, base j)) &&
  (created.all fun j => s.readU64 (base j + 80) == 0 && t.readU64 (base j + 80) != 0) &&
  kept s t pool && kept s t till && all.all fun i => (own ++ js).contains i || kept s t (base i)

/-! ### The two runs, one after the other -/

/-- The accounts of `ReserveMarket` by their positions in `Graduate`. -/
def places : List UInt64 := [0, 12, 10, 7, 13, 24, 27, 18, 4, 2]

def reserving : SvmState :=
  lay (places.map (fun i => (given, base i)) ++ [(old, base 1), (old, base 21)]) (given.writeU64 (data + 1) 3)
def reserved := reserveMarket arr data prog reserving
def after : SvmState := exit reserved reserving

/- The payer and the DEX were there; the market is created. -/
#guard founds reserved reserving 10 [] [0, 2] [0, 1, 2] [1]

/-- One slot later. The price is the same. -/
def graduating : SvmState :=
  lay ((List.range 30).map (fun i => if i == 12 then (after, base 1) else (given, base (UInt64.ofNat i))) ++
    [(old, base 1), (old, base 21)]) { given with slot := 1001 }
def graduated := quick arr data prog graduating
def final : SvmState := exit graduated graduating

/-- The new pool as its own history begins: a pool's mark and length, no locked share, epoch zero, nothing unpaid, and a release
    escrow that it names, that belongs to the Token program and that is empty. The receiver of the reserve is closed. -/
def begins (t : SvmState) : Bool :=
  ownedBy programId (t, base 1) && t.readU64 (base 1 + 80) == poolSize && t.readU64 (base 1 + 88) == poolMagic &&
    books (t, base 1) == (0, 0, 0) && isTill (t, base 17) (base 1) &&
    (recorded.all fun o => !sameKey t (base 1 + 88 + o - 8) (base 17)) && held t (base 17) == 0 &&
    sameKey t (base 1 + 88 + Pool.releaseEscrow - 8) (base 17) && t.readU64 (base 8 + 80) == 0

/- One line for all, so that the run is made once. Of the nine accounts that are created, all without data at the entry, the
   receiver, 8, is closed again, so `founds` is asked about the other eight. -/
#guard founds graduated graduating 30 [1] [0, 9, 11, 25, 26] [0, 8, 9, 11, 12, 14, 15, 16, 17, 19, 21, 22, 24, 25, 26]
  (unborn.erase 8) && graduating.readU64 (base 8 + 80) == 0 && begins final

/-! ### The premises can be met (proved) -/

/-- Thirty accounts without data, the key of account `i` begins with `100 + i`, and the id of the Wrapper. -/
def words : List (UInt64 × UInt64) :=
  rows 30 ++ (empty 30 ++ ((List.range 30).flatMap fun k =>
    let x := 0x400000000 + 0x10000 * UInt64.ofNat k
    [(x + 8, 100 + UInt64.ofNat k), (x + 40, 0), (x + 48, 0), (x + 56, 0), (x + 64, 0)]) ++
    [(prog, 1), (prog + 8, 0), (prog + 16, 0), (prog + 24, 0)])

/-- The premises of `Founding` about the entry state hold together in one memory, with a pool that has no locked share, for the
    thirty accounts of `Graduate` and for the first ten as those of `ReserveMarket`. Even all thirty differ in their keys from each
    other, from the pool and from its release escrow, and none has a mark. That the program accepts a run from this state is not
    shown here; the `#guard` lines above have accepted runs from other states. -/
theorem founding_met : ∃ (s : SvmState), Laid s arr ∧ Ten s arr ∧ 21000 ≤ s.stackSp.toNat ∧ Spaced (roomOf s) s arr 30 ∧
    Lengths (roomOf s) s arr 30 ∧ readPubkey s prog = wrapperKey ∧ PoolOf wrapperKey tillKey (bank 0 poolKey) ∧
    Till poolKey (bank 0 tillKey) ∧ Distinct poolKey tillKey ∧ Mute poolKey tillKey s arr prog 30 ∧ Loaded (bank 0) s arr 30 ∧
    (∀ i j : UInt64, i.toNat < 30 → j.toNat < 30 → nameOf s arr i = nameOf s arr j → i = j) ∧
    ∀ j : UInt64, j.toNat < 30 → poolKey ≠ nameOf s arr j ∧ tillKey ≠ nameOf s arr j ∧
      ¬ Marked wrapperKey (image s (role s arr j)) := by
  have at_ : ∀ i : UInt64, i.toNat < 30 → (still blank words).readU64 (arr + 8 * i) = 0x400000000 + 0x10000 * i :=
    listed_row fun k => GraduationProofs.word (by revert k; decide +kernel) (by revert k; decide +kernel) (by decide +kernel)
  have sp := (still_keeps blank words).1
  have fact (o : UInt64) (v : UInt64 → UInt64) (h : ∀ k : Fin 30, (still blank words).readU64 (0x400000000 + 0x10000 *
      UInt64.ofNat k.val + o) = v (UInt64.ofNat k.val)) (i : UInt64) (li : i.toNat < 30) :
      (still blank words).readU64 (0x400000000 + 0x10000 * i + o) = v i := by
    have := h ⟨i.toNat, li⟩
    simpa only [UInt64.ofNat_toNat] using this
  have size := fact 80 (fun _ => 0) fun k =>
    GraduationProofs.word (by revert k; decide +kernel) (by revert k; decide +kernel) (by decide +kernel)
  have name := fact 8 (fun i => 100 + i) fun k =>
    GraduationProofs.word (by revert k; decide +kernel) (by revert k; decide +kernel) (by decide +kernel)
  have own0 := fact 40 (fun _ => 0) fun k =>
    GraduationProofs.word (by revert k; decide +kernel) (by revert k; decide +kernel) (by decide +kernel)
  have own1 := fact 48 (fun _ => 0) fun k =>
    GraduationProofs.word (by revert k; decide +kernel) (by revert k; decide +kernel) (by decide +kernel)
  have own2 := fact 56 (fun _ => 0) fun k =>
    GraduationProofs.word (by revert k; decide +kernel) (by revert k; decide +kernel) (by decide +kernel)
  have own3 := fact 64 (fun _ => 0) fun k =>
    GraduationProofs.word (by revert k; decide +kernel) (by revert k; decide +kernel) (by decide +kernel)
  have id : readPubkey (still blank words) prog = wrapperKey := by
    unfold readPubkey wrapperKey
    rw [show (still blank words).readU64 prog = 1 from GraduationProofs.word (by decide +kernel) (by decide +kernel)
      (by decide +kernel),
      show (still blank words).readU64 (prog + 8) = 0 from
        GraduationProofs.word (by decide +kernel) (by decide +kernel) (by decide +kernel),
      show (still blank words).readU64 (prog + 16) = 0 from
        GraduationProofs.word (by decide +kernel) (by decide +kernel) (by decide +kernel),
      show (still blank words).readU64 (prog + 24) = 0 from
        GraduationProofs.word (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  have lens : ∀ y, (still blank words).callerSlotOrigDataLens y = some 0 := still_record blank words
  generalize still blank words = s at *
  have first (i : UInt64) (li : i.toNat < 30) : (nameOf s arr i).w0 = 100 + i := by
    unfold nameOf role readPubkey
    rw [at_ i li]
    exact name i li
  have input : Payment.Input s arr 30 :=
    { low := by rw [sp]; decide
      high := by decide
      acc := fun i li => by rw [at_ i li]; exact row_account li
      apart := fun i j li lj => by
        rw [at_ i li, at_ j lj]
        rcases row_apart li lj with q | q
        · exact .inl q.1
        · exact .inr q.2 }
  have distinct (i j : UInt64) (li : i.toNat < 30) (lj : j.toNat < 30) (q : s.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * j)) :
      i = j := by
    rw [at_ i li, at_ j lj] at q
    rcases row_apart li lj with r | r
    · exact r.2
    · have := congrArg UInt64.toNat q
      have := r.2
      omega
  have none_ (i : UInt64) (li : i.toNat < 30) : image s (role s arr i) = ⟨⟨0, 0, 0, 0⟩, 0, fun _ => 0⟩ := by
    unfold image role readPubkey
    rw [at_ i li, size i li]
    have e (o : UInt64) : (0x400000000 + 0x10000 * i + 40 + o : UInt64) = 0x400000000 + 0x10000 * i + (40 + o) :=
      UInt64.add_assoc ..
    rw [own0 i li, e 8, e 16, e 24, show (40 + 8 : UInt64) = 48 from rfl, show (40 + 16 : UInt64) = 56 from rfl,
      show (40 + 24 : UInt64) = 64 from rfl, own1 i li, own2 i li, own3 i li]
    congr 1
  have large (i : UInt64) (li : i.toNat < 30) : (100 + i : UInt64).toNat = 100 + i.toNat := by rw [UInt64.toNat_add]; simp; omega
  have other (i : UInt64) (li : i.toNat < 30) : poolKey ≠ nameOf s arr i ∧ tillKey ≠ nameOf s arr i := by
    constructor <;> intro q <;> have q := congrArg UInt64.toNat ((congrArg Pubkey.w0 q).trans (first i li)) <;> rw [large i li] at q
    · have : (poolKey.w0).toNat = 2 := rfl
      omega
    · have : (tillKey.w0).toNat = 3 := rfl
      omega
  have ten {i : UInt64} (l : i.toNat < 10) : i.toNat < 30 := by omega
  refine ⟨s, ⟨⟨input, distinct⟩, by rw [sp]; decide, by rw [sp]; decide⟩,
    ⟨⟨input.low, by decide, fun i l => input.acc i (ten l), fun i j l l' => input.apart i j (ten l) (ten l')⟩,
      fun i j l l' => distinct i j (ten l) (ten l'), by rw [sp]; decide, by rw [sp]; decide⟩, by rw [sp]; decide,
    fun i j li lj => ?_, fun i li => ?_, id, pool_is 0, (till_is 0).1, distinct_is,
    fun i li => ⟨fun _ => ⟨(other i li).1.symm, (other i li).2.symm⟩, fun q _ => ?_⟩, fun i li => ?_,
    fun i j li lj q => ?_, fun i li => ?_⟩
  · rw [at_ i li, at_ j lj]
    exact row_beside li lj (by unfold roomOf; rw [size i li]; decide)
  · rw [at_ i li]
    exact ⟨0, lens _, by rw [size i li]; decide, by unfold roomOf; rw [size i li]; decide⟩
  · have o : readPubkey s (role s arr i + 40) = ⟨0, 0, 0, 0⟩ := congrArg Stored.owner (none_ i li)
    rw [o, id] at q
    exact absurd q (by decide)
  · rw [none_ i li]
    unfold bank
    rw [ite_eq_right (other i li).1.symm, ite_eq_right (other i li).2.symm]
  · have q := (first i li).symm.trans ((congrArg Pubkey.w0 q).trans (first j lj))
    have q := congrArg UInt64.toNat q
    rw [large i li, large j lj] at q
    exact UInt64.toNat.inj (by omega)
  · refine ⟨(other i li).1, (other i li).2, fun m => ?_⟩
    have := m.1
    rw [none_ i li] at this
    exact absurd this (by decide)

/-- A state in which `Identity`, opcode 1, is asked with the right commitment. -/
def asking : SvmState :=
  GraduationProofs.put blank [(data, 0), (data + 16, data + 63), (data + 24, 33), (data + 63, 1), (data + 64, COMMITMENT_0),
    (data + 72, COMMITMENT_1),
    (data + 80, COMMITMENT_2), (data + 88, COMMITMENT_3)]

/-- The premises of `Answering` hold together, the accepted run included. The instruction's data begins with the opcode. -/
theorem answering_met (B : Bank) : Answering B B asking asking arr data ∧ asking.readU8 (asking.readU64 (data + 16)) = 1 := by
  have w (p v : UInt64) (h : GraduationProofs.seen p [(data, 0), (data + 16, data + 63), (data + 24, 33), (data + 63, 1),
      (data + 64, COMMITMENT_0),
      (data + 72, COMMITMENT_1), (data + 80, COMMITMENT_2), (data + 88, COMMITMENT_3)] none = some v) (l : p.toNat + 8 < 2 ^ 64) :
      asking.readU64 p = v := GraduationProofs.word h (by omega) (by decide +kernel)
  have count : asking.readU64 data = 0 := w _ _ (by decide +kernel) (by decide)
  have start : asking.readU64 (data + 16) = data + 63 := w _ _ (by decide +kernel) (by decide)
  refine ⟨⟨?_, ?_⟩, by rw [start]; decide +kernel⟩
  · have load {p o v : UInt64} (h : asking.readU64 (p + o) = v) : loadU64 p o asking = .ok v asking := load64_ok.mpr ⟨h.symm, rfl⟩
    have key : keyIs (data + 63 + 1) COMMITMENT_0 COMMITMENT_1 COMMITMENT_2 COMMITMENT_3 asking = .ok true asking := by
      unfold keyIs
      refine bind_ok.mpr ⟨_, _, load (w (data + 63 + 1 + 0) COMMITMENT_0 (by decide +kernel) (by decide)), ?_⟩
      refine bind_ok.mpr ⟨_, _, load (w (data + 63 + 1 + 8) COMMITMENT_1 (by decide +kernel) (by decide)), ?_⟩
      refine bind_ok.mpr ⟨_, _, load (w (data + 63 + 1 + 16) COMMITMENT_2 (by decide +kernel) (by decide)), ?_⟩
      refine bind_ok.mpr ⟨_, _, load (w (data + 63 + 1 + 24) COMMITMENT_3 (by decide +kernel) (by decide)), ?_⟩
      exact pure_ok.mpr ⟨by decide, rfl⟩
    unfold runIdentity shape
    simp only [bind_assoc]
    refine bind_ok.mpr ⟨_, _, load (w (data + 24) 33 (by decide +kernel) (by decide)), ?_⟩
    refine bind_ok.mpr ⟨(), _, require_ok.mpr ⟨by decide, rfl⟩, ?_⟩
    refine bind_ok.mpr ⟨_, _, load (w (data + 0) 0 (by decide +kernel) (by decide)), ?_⟩
    refine bind_ok.mpr ⟨(), _, require_ok.mpr ⟨by decide, rfl⟩, ?_⟩
    refine bind_ok.mpr ⟨_, _, load (w (data + 16) (data + 63) (by decide +kernel) (by decide)), ?_⟩
    refine bind_ok.mpr ⟨_, _, key, ?_⟩
    exact require_ok.mpr ⟨rfl, rfl⟩
  · rw [count]
    exact ⟨fun i li => absurd li (Nat.not_lt_zero _), fun _ _ => rfl⟩

end PerpUpG0004.LpFoundedChecks
