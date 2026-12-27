/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What `Wrapper.executeLpRequest` checks and writes before it prices a request or returns it: the marks of the pool, the request
  and the reserved lot, the keys that the pool and the request record, and the five words for the end of the request.
-/
import PerpUpG0004.LpExecuted

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.LpRequestSteps

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls
open PerpUpG0004.LpFeesSettled PerpUpG0004.LpCreated PerpUpG0004.LpCohortCalls PerpUpG0004.LpCohortStages
open PerpUpG0004.LpRedeemSteps PerpUpG0004.LpRedeemed
open PerpUpG0004.LpCollected (role)

instance (a b c : UInt64) (n : UInt32) : Silent (requestSeeds a b c n) := by silent [requestSeeds]
instance (a b c : UInt64) : Silent (lpRequest a b c) := by silent [lpRequest]
instance (a b c d : UInt64) : Silent (reservedLot a b c d) := by silent [reservedLot]
instance (r : UInt64) : Silent (hasLot r) := by silent [hasLot]
instance (a b c : UInt64) : Silent (checkExecution a b c) := by silent [checkExecution]
instance (a b c : UInt64) : Silent (pricesRequest a b c) := by silent [pricesRequest]

/-! ### The records -/

/-- `request` has the marks of a request to `pool` of this program: the program owns the account, and length, mark and pool are a
    request's. The kind is 0 or 1, and only kind 1 has flags. -/
structure IsRequest (s : SvmState) (request pool program : UInt64) : Prop where
  owner : readPubkey s (request + 40) = readPubkey s program
  size : s.readU64 (request + 80) = requestSize
  mark : s.readU64 (request + 88) = requestMagic
  pool_ : readPubkey s (request + 88 + Req.pool) = readPubkey s (pool + 8)
  kind : s.readU8 (request + 88 + Req.kind) ≤ 1
  flags : s.readU8 (request + 88 + Req.kind) = 1 ∨ s.readU8 (request + 88 + Req.flags) = 0

theorem request_ok {request pool program r : UInt64} {s t : SvmState} (h : lpRequest request pool program s = .ok r t)
    (room : 232 ≤ s.stackSp.toNat) (n : Near s (request + 88)) :
    r = request + 88 ∧ Uses 232 s t ∧ IsRequest s request pool program := by
  steps [lpRequest, requestSeeds] at h
  obtain ⟨a, b, c, d, m, _, al, _, _, ⟨_, _, h1, _, _, h2, h3⟩, _, _, h4, k, f, -, rfl, rfl⟩ := h
  obtain ⟨z, -, us⟩ := alloc_ok al (by decide) room
  have e : recordBlock.toNat = 232 := rfl
  have w : UInt64.toNat m + 232 < 2 ^ 64 := by have : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toBitVec.isLt; omega
  have u := us.wrote ((((in32 (by decide) w).also (start_wrote h1 (by decide) w)).also ((part_in h2 (by decide) w).also (part_in h3
    (by decide) w))).also ((stored_wrote h4 (by decide) (by omega)).wide (Nat.le_refl _) (by omega))) (by omega)
  rw [data_at, u.byte n (by decide)] at k
  rw [data_at, u.byte n (by decide), u.byte n (by decide)] at f
  exact ⟨rfl, u, of_decide_eq_true a, eq_of_beq b, eq_of_beq c, of_decide_eq_true d, of_decide_eq_true k, by simpa using f⟩

/-- `lot` has the marks of a lot that is reserved for the request with its data at `r`: no shares are in it, it has the number
    that the request names and the request's nonce as its start, and pool and holder are those of the request. -/
structure IsReserved (s : SvmState) (lot pool r program : UInt64) : Prop where
  owner : readPubkey s (lot + 40) = readPubkey s program
  size : s.readU64 (lot + 80) = lotSize
  mark : s.readU64 (lot + 88) = lotMagic
  empty : s.readU64 (lot + 88 + Lot.lock) = 0
  number : s.readU32 (lot + 88 + Lot.number) = s.readU32 (r + Req.lockLot)
  start : s.readU64 (lot + 88 + Lot.start) = (s.readU32 (r + Req.nonce)).toUInt64
  pool_ : readPubkey s (pool + 8) = readPubkey s (lot + 88 + Lot.pool)
  holder : readPubkey s (lot + 88 + Lot.holder) = readPubkey s (r + Req.user)

theorem reserved_ok {lot pool r program : UInt64} {u : Unit} {s t : SvmState} (h : reservedLot lot pool r program s = .ok u t)
    (room : 232 ≤ s.stackSp.toNat) : Uses 232 s t ∧ IsReserved s lot pool r program := by
  steps [reservedLot, lotSeeds, key_ok] at h
  obtain ⟨a, b, c, d, e, f, g, m, _, al, _, _, ⟨_, _, h1, _, _, h2, h3⟩, h4⟩ := h
  obtain ⟨z, -, us⟩ := alloc_ok al (by decide) room
  have n : recordBlock.toNat = 232 := rfl
  have w : UInt64.toNat m + 232 < 2 ^ 64 := by have : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toBitVec.isLt; omega
  simp only [Bool.and_eq_true] at c
  exact ⟨us.wrote ((((in32 (by decide) w).also (start_wrote h1 (by decide) w)).also ((part_in h2 (by decide) w).also (part_in h3
    (by decide) w))).also ((stored_wrote h4 (by decide) (by omega)).wide (Nat.le_refl _) (by omega))) (by omega),
    of_decide_eq_true a, eq_of_beq b, eq_of_beq c.1, eq_of_beq c.2, eq_of_beq d, eq_of_beq e, f, of_decide_eq_true g⟩

/-! ### The accounts -/

/-- What is stated of the keys that `checkExecution` checks: share mint, market, portfolio, deposit escrow and share escrow, which
    the pool records, and those of fixed programs and the quote mint. The program also checks the price feed, the fee escrow and
    the mint reference, which are not part of it. -/
structure ExecutionAccounts (s : SvmState) (program : UInt64) (a : UInt64 → UInt64) : Prop where
  signed : s.readU8 (a 0 + 1) ≠ 0
  pool : IsPool s (a 1) program
  share : readPubkey s (a 2 + 8) = readPubkey s (a 1 + 88 + Pool.shareMint)
  market : readPubkey s (a 3 + 8) = readPubkey s (a 1 + 88 + Pool.market)
  portfolio : readPubkey s (a 4 + 8) = readPubkey s (a 1 + 88 + Pool.portfolio)
  quote : readPubkey s (a 10 + 8) = quoteMint
  token : readPubkey s (a 11 + 8) = tokenProgram
  core : readPubkey s (a 12 + 8) = coreProgram
  deposits : readPubkey s (a 18 + 8) = readPubkey s (a 1 + 88 + Pool.depositEscrow)
  shares : readPubkey s (a 19 + 8) = readPubkey s (a 1 + 88 + Pool.shareEscrow)

theorem executor_ok {arr program count : UInt64} {u : Unit} {s t : SvmState} (h : checkExecution arr program count s = .ok u t)
    (i : Input s arr 21) (room : 4096 ≤ s.stackSp.toNat) : Uses 368 s t ∧ ExecutionAccounts s program (role s arr) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have in' (k : UInt64) (l : k.toNat < 21) : Near s (role s arr k) ∧ Near s (role s arr k + 88) := near (i.acc k l) top
  have tail {s : SvmState} (h : (do
      let p ← lpPool (← acc arr 1) program
      blockBindings (arr + 8) p program
      requireKey (← acc arr 18) (p + Pool.depositEscrow) errPosition
      requireKey (← acc arr 19) (p + Pool.shareEscrow) errPosition) s = .ok u t) (i : Input s arr 21)
      (room : 4096 ≤ s.stackSp.toNat) (signed : s.readU8 (role s arr 0 + 1) ≠ 0) : Uses 368 s t ∧ ExecutionAccounts s program (role s arr) :=
        by
    have h1 := i.low; have h2 := i.high
    have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
    have in' (k : UInt64) (l : k.toNat < 21) : Near s (role s arr k) ∧ Near s (role s arr k + 88) := near (i.acc k l) top
    steps [acc_ok] at h
    obtain ⟨_, _, pl, _, _, bb, _, _, k1, k2⟩ := h
    obtain ⟨rfl, u1, isPool⟩ := pool_ok pl (by omega)
    obtain ⟨u2, share, quote, token, market, portfolio, core⟩ := bindings_ok bb ((block_of i (by decide)).keep u1.ran) (by
      have := u1.room; omega)
    have u := u1.trans u2
    obtain ⟨e18, ek⟩ := key_ok.mp k1
    obtain rfl := ek.symm
    obtain ⟨e19, ek⟩ := key_ok.mp k2
    obtain rfl := ek.symm
    have at1 (j : UInt64) (l : j.toNat < 21) := i.same u1.ran j l
    have at2 (j : UInt64) (l : j.toNat < 21) := i.same u.ran j l
    have nm (j : UInt64) (l : j.toNat < 21) := u1.name (in' j l).1 (o := 8) (by decide)
    have pn := (in' 1 (by decide)).2
    simp only [acct_role] at share quote token market portfolio core
    refine ⟨u, signed, isPool, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have e := share
      rw [show Blk.shareMint + 1 = (2 : UInt64) by
        decide, at1 2 (by decide), nm 2 (by decide), u1.name pn (by decide)] at e; exact e
    · have e := market
      rw [show Blk.market + 1 = (3 : UInt64) by decide, at1 3 (by decide), nm 3 (by decide), u1.name pn (by decide)] at e; exact e
    · have e := portfolio
      rw [show Blk.portfolio + 1 = (4 : UInt64) by decide, at1 4 (by decide), nm 4 (by decide), u1.name pn (by decide)] at e
      exact e
    · have e := quote
      rw [show Blk.quote + 1 = (10 : UInt64) by decide, at1 10 (by decide), nm 10 (by decide)] at e; exact e
    · have e := token
      rw [show Blk.token + 1 = (11 : UInt64) by decide, at1 11 (by decide), nm 11 (by decide)] at e; exact e
    · have e := core
      rw [show Blk.core + 1 = (12 : UInt64) by decide, at1 12 (by decide), nm 12 (by decide)] at e; exact e
    · rw [at2 18 (by decide), u.name (in' 18 (by decide)).1 (by decide), u.name pn (by decide)] at e18; exact e18
    · rw [at2 19 (by decide), u.name (in' 19 (by decide)).1 (by decide), u.name pn (by decide)] at e19; exact e19
  steps [checkExecution, acc_ok, signed_ok] at h
  obtain ⟨signed, _, _, w1, _, _, bw, _, _, w2, _, _, w3, _, _, w4, _, _, w5, _, _, w6, _, _, w7, h⟩ := h
  obtain rfl := writes_ok w1
  obtain rfl := block_writable bw
  obtain rfl := writes_ok w2
  obtain rfl := writes_ok w3
  obtain rfl := writes_ok w4
  obtain rfl := writes_ok w5
  obtain rfl := writes_ok w6
  obtain rfl := writes_ok w7
  split at h
  · obtain ⟨_, _, l, h⟩ := bind_ok.mp h
    obtain rfl := (reads l).symm
    obtain ⟨_, _, w8, k⟩ := bind_ok.mp h
    obtain rfl := writes_ok w8
    exact tail k i room signed
  · exact tail h i room signed

/-- Whether the request reserved a lot. -/
theorem lot_asked {r : UInt64} {b : Bool} {s t : SvmState} (h : hasLot r s = .ok b t) : t = s ∧
    (b = true ↔ s.readU8 (r + Req.kind) = 1 ∧ (s.readU8 (r + Req.flags)).toUInt64 &&& 4 = 0) := by
  steps [hasLot] at h
  obtain ⟨rfl, rfl⟩ := h
  simp [flagNoLock]

/-- The reading of the clock and the decision whether the request is priced touch the 40 bytes at `clock` alone. -/
theorem prices_wrote {arr r clock : UInt64} {b : Bool} {s t : SvmState} (h : pricesRequest arr r clock s = .ok b t)
    (w : clock.toNat + 40 < 2 ^ 64) : Wrote clock.toNat 40 s t := by
  unfold pricesRequest at h
  obtain ⟨_, _, l, h⟩ := bind_ok.mp h
  obtain rfl := (reads l).symm
  obtain ⟨_, _, l, h⟩ := bind_ok.mp h
  obtain rfl := (reads l).symm
  obtain ⟨_, _, l, h⟩ := bind_ok.mp h
  obtain rfl := (reads l).symm
  split at h
  · obtain ⟨-, rfl⟩ := pure_ok.mp h
    exact ⟨fun _ _ => rfl, rfl, rfl⟩
  steps [readClock] at h
  obtain ⟨_, ⟨_, _, ck, -, -, rfl⟩, -, rfl⟩ := h
  exact clock_wrote ck w

/-! ### The function up to the decision -/

/-- `Wrapper.executeLpRequest` up to the decision whether the request is priced. It returns the place of the five words for the
    end of the request, that of the request's data, that of the clock, and the decision. -/
def opened (arr program count : UInt64) : SolanaM (UInt64 × UInt64 × UInt64 × Bool) := do
  checkExecution arr program count
  let pool ← acc arr 1
  let request ← acc arr 14
  let r ← lpRequest request pool program
  SolanaM.require ((← loadU8 r Req.state).toUInt64 == statePending) errNotPending
  let lotted ← hasLot r
  SolanaM.require (count == (if lotted then 21 else 20)) errAccounts
  requireKey (← acc arr 15) (r + Req.user) errRequest
  requireKey (← acc arr 16) (r + Req.quoteAcc) errRequest
  requireKey (← acc arr 17) (r + Req.shareAcc) errRequest
  let way ← stackAlloc Way.block
  storeU64 way Way.token (← acc arr 11)
  storeU64 way Way.pool pool
  storeU64 way Way.owner (← acc arr 15)
  storeU64 way Way.request request
  storeU64 way Way.lot (← acc arr 20)
  if lotted then reservedLot (← acc arr 20) pool r program
  let clock ← stackAlloc 40
  let priced ← pricesRequest arr r clock
  return (way, r, clock, priced)

instance (a b c : UInt64) : Silent (opened a b c) := by silent [opened]

/-- What follows `opened` in the program. -/
theorem request_split (arr program count : UInt64) : executeLpRequest arr program count = (do
    let x ← opened arr program count
    if x.2.2.2 then executePriced arr x.1 x.2.1 x.2.2.1 else returnAsset arr x.1 x.2.1) := by
  unfold executeLpRequest opened priceOrReturn
  simp only [bind_assoc]
  repeat refine congrArg _ (funext fun _ => ?_)
  split <;> simp only [bind_assoc, pure_bind]

/-- What the checks of an accepted run say about the entry `s`: the accounts whose keys the pool records, a pending request to
    this pool, its owner and the owner's two token accounts by the keys that the request records, and the reserved lot if there
    is one. `count` is the number of accounts that the instruction has. -/
structure Checked (s : SvmState) (arr program count : UInt64) : Prop where
  accounts : ExecutionAccounts s program (role s arr)
  request : IsRequest s (role s arr 14) (role s arr 1) program
  pending : s.readU8 (role s arr 14 + 88 + Req.state) = 0
  owner : readPubkey s (role s arr 15 + 8) = readPubkey s (role s arr 14 + 88 + Req.user)
  quoteAcc : readPubkey s (role s arr 16 + 8) = readPubkey s (role s arr 14 + 88 + Req.quoteAcc)
  shareAcc : readPubkey s (role s arr 17 + 8) = readPubkey s (role s arr 14 + 88 + Req.shareAcc)
  lotted : s.readU8 (role s arr 14 + 88 + Req.kind) = 1 → (s.readU8 (role s arr 14 + 88 + Req.flags)).toUInt64 &&& 4 = 0 →
    count = 21 ∧ IsReserved s (role s arr 20) (role s arr 1) (role s arr 14 + 88) program
  plain : ¬ (s.readU8 (role s arr 14 + 88 + Req.kind) = 1 ∧ (s.readU8 (role s arr 14 + 88 + Req.flags)).toUInt64 &&& 4 = 0) →
    count = 20

theorem IsReserved.same {k : Nat} {s t : SvmState} {l p r g : UInt64} (i : IsReserved t l p r g) (u : Uses k s t)
    (n : Near s l ∧ Near s (l + 88)) (m : Near s p) (o : Near s r) (q : Near s g) : IsReserved s l p r g := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := i
  have r32 {x y : UInt64} (nx : Near s x) (l : y.toNat ≤ 4096) : t.readU32 (x + y) = s.readU32 (x + y) := by
    have a1 := nx.1; have a2 := nx.2
    have e : (x + y).toNat = x.toNat + y.toNat := plus (by omega)
    exact u.r32 (by omega) (by omega)
  have z := u.word (o := 0) n.2 (by decide)
  have y := u.name (o := 0) q (by decide)
  rw [UInt64.add_zero] at z y
  exact ⟨(u.name n.1 (by decide)).symm.trans (h1.trans y), (u.word n.1 (by decide)).symm.trans h2, z.symm.trans h3,
    (u.word n.2 (by decide)).symm.trans h4, by rw [← r32 n.2 (by decide), ← r32 o (by decide)]; exact h5,
    by rw [← u.word n.2 (by decide), ← r32 o (by decide)]; exact h6,
    (u.name m (by decide)).symm.trans (h7.trans (u.name n.2 (by decide))),
    (u.name n.2 (by decide)).symm.trans (h8.trans (u.name o (by decide)))⟩

theorem IsRequest.same {k : Nat} {s t : SvmState} {x p g : UInt64} (i : IsRequest t x p g) (u : Uses k s t)
    (n : Near s x ∧ Near s (x + 88)) (m : Near s p) (q : Near s g) : IsRequest s x p g := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := i
  have z := u.word (o := 0) n.2 (by decide)
  have y := u.name (o := 0) q (by decide)
  rw [UInt64.add_zero] at z y
  rw [u.byte n.2 (by decide)] at h5 h6
  rw [u.byte n.2 (by decide)] at h6
  exact ⟨(u.name n.1 (by decide)).symm.trans (h1.trans y), (u.word n.1 (by decide)).symm.trans h2, z.symm.trans h3,
    (u.name n.2 (by decide)).symm.trans (h4.trans (u.name m (by decide))), h5, h6⟩

/-- The five words at `way`, one after the other. -/
theorem five_words {s : SvmState} {way a b c d e : UInt64} (w : way.toNat + 40 < 2 ^ 64) :
    let t := ((((s.writeU64 way a).writeU64 (way + Way.pool) b).writeU64 (way + Way.owner) c).writeU64
      (way + Way.request) d).writeU64
      (way + Way.lot) e
    Wrote way.toNat 40 s t ∧ t.readU64 way = a ∧ t.readU64 (way + Way.pool) = b ∧ t.readU64 (way + Way.owner) = c ∧
      t.readU64 (way + Way.request) = d ∧ t.readU64 (way + Way.lot) = e := by
  have o8 : (way + Way.pool).toNat = way.toNat + 8 := plus (n := 8) (by simp; omega)
  have o16 : (way + Way.owner).toNat = way.toNat + 16 := plus (n := 16) (by simp; omega)
  have o24 : (way + Way.request).toNat = way.toNat + 24 := plus (n := 24) (by simp; omega)
  have o32 : (way + Way.lot).toNat = way.toNat + 32 := plus (n := 32) (by simp; omega)
  have k (y : SvmState) (p q v : UInt64) (l : p.toNat + 8 < 2 ^ 64) (l' : q.toNat + 8 < 2 ^ 64) (d : q.toNat + 8 ≤ p.toNat ∨
      p.toNat + 8 ≤ q.toNat) : (y.writeU64 p v).readU64 q = y.readU64 q := (wrote64 y l).r64 (by omega) (by omega)
  dsimp only
  refine ⟨((((wrote64 s (by omega)).wide (Nat.le_refl _) (by omega)).also (in64 (o := Way.pool) (by decide) (by omega))).also ((in64
    (o := Way.owner) (by decide) (by omega)).also (in64 (o := Way.request) (by decide) (by omega)))).also (in64 (o := Way.lot) (by
    decide) (by omega)), ?_, ?_, ?_, ?_, SvmState.readU64_writeU64_same ..⟩
  · rw [k _ _ way _ (by omega) (by omega) (by omega), k _ _ way _ (by omega) (by omega) (by omega), k _ _ way _ (by omega) (by
      omega)
      (by omega), k _ _ way _ (by omega) (by omega) (by omega), SvmState.readU64_writeU64_same]
  · rw [k _ _ _ _ (by omega) (by omega) (by omega), k _ _ _ _ (by omega) (by omega) (by omega), k _ _ _ _ (by omega) (by omega) (by
      omega), SvmState.readU64_writeU64_same]
  · rw [k _ _ _ _ (by omega) (by omega) (by omega), k _ _ _ _ (by omega) (by omega) (by omega), SvmState.readU64_writeU64_same]
  · rw [k _ _ _ _ (by omega) (by omega) (by omega), SvmState.readU64_writeU64_same]

theorem party_uses {k : Nat} {s t : SvmState} {arr way : UInt64} (p : Party s arr way) (i : Input s arr 21) (u : Uses k s t) :
    Party t arr way := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := p.low; have h2 := p.high; have h3 := i.high; have h4 := u.low
  have w (o : UInt64) (l : o.toNat ≤ 32) : t.readU64 (way + o) = s.readU64 (way + o) := by
    have : (way + o).toNat = way.toNat + o.toNat := plus (by omega)
    exact u.r64 (by omega) (by omega)
  have r (j : UInt64) (l : j.toNat < 21) : role t arr j = role s arr j := i.same u.ran j l
  exact ⟨by omega, h2, (u.r64 (by omega) (by omega)).trans (p.token.trans (r 11 (by decide)).symm),
    (w _ (by decide)).trans (p.pool.trans (r 1 (by decide)).symm), (w _ (by decide)).trans (p.owner.trans (r 15 (by decide)).symm),
    (w _ (by decide)).trans (p.request.trans (r 14 (by decide)).symm), (w _ (by decide)).trans (p.lot.trans (r 20 (by
      decide)).symm)⟩

/-- **The checks.** They write to new stack alone, and leave the five words at `way` for the end of the request. -/
theorem opened_ok {arr program count way r clock : UInt64} {priced : Bool} {s t : SvmState}
    (h : opened arr program count s = .ok (way, r, clock, priced) t) (i : Input s arr 21) (room : 4096 ≤ s.stackSp.toNat)
    (own : Near s program) : r = role s arr 14 + 88 ∧ Uses 912 s t ∧ Checked s arr program count ∧ Party t arr way := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have in' (k : UInt64) (l : k.toNat < 21) : Near s (role s arr k) ∧ Near s (role s arr k + 88) := near (i.acc k l) top
  unfold opened at h
  obtain ⟨_, a, ch, h⟩ := bind_ok.mp h
  obtain ⟨ua, accounts⟩ := executor_ok ch i room
  have ia := i.keep ua.ran
  have ra (j : UInt64) (l : j.toNat < 21) := i.same ua.ran j l
  have q1 := ua.room; have q2 := ua.low
  steps [acc_ok] at h
  obtain ⟨_, b, rq, wait, lotted, _, lt, cnt, _, _, k1, _, _, k2, _, _, k3, w, c, al, h⟩ := h
  rw [ra 14 (by decide), ra 1 (by decide)] at rq h
  obtain ⟨rfl, ub, isReq⟩ := request_ok rq (by omega) (near (i.acc 14 (by decide)) (by omega)).2
  obtain ⟨rfl, asked⟩ := lot_asked lt
  obtain ⟨e15, q⟩ := key_ok.mp k1
  obtain rfl := q.symm
  obtain ⟨e16, q⟩ := key_ok.mp k2
  obtain rfl := q.symm
  obtain ⟨e17, q⟩ := key_ok.mp k3
  obtain rfl := q.symm
  have u := ua.trans ub
  have q3 := u.room; have q4 := u.low
  have rb (j : UInt64) (l : j.toNat < 21) := i.same u.ran j l
  have p14 := in' 14 (by decide)
  rw [rb 15 (by decide), u.name (in' 15 (by decide)).1 (by decide), u.name p14.2 (by decide)] at e15
  rw [rb 16 (by decide), u.name (in' 16 (by decide)).1 (by decide), u.name p14.2 (by decide)] at e16
  rw [rb 17 (by decide), u.name (in' 17 (by decide)).1 (by decide), u.name p14.2 (by decide)] at e17
  rw [u.byte p14.2 (by decide)] at wait
  rw [u.byte p14.2 (by decide), u.byte p14.2 (by decide)] at asked
  have pend : s.readU8 (role s arr 14 + 88 + Req.state) = 0 := UInt8.toNat_inj.mp (by
    simpa [statePending] using congrArg UInt64.toNat (eq_of_beq wait))
  obtain ⟨ew, sw, us⟩ := alloc_ok al (by decide) (by change 40 ≤ _; omega)
  have n40 : Way.block.toNat = 40 := rfl
  have u2 := u.trans us
  have rc (j : UInt64) (l : j.toNat < 21) := i.same u2.ran j l
  have slot (y : SvmState) (o v j : UInt64) (l : o.toNat ≤ 32) (l' : j.toNat < 21) : (y.writeU64 (w + o) v).readU64 (arr + 8 * j) =
      y.readU64 (arr + 8 * j) := by
    have e1 : (8 * j).toNat = 8 * j.toNat := by rw [UInt64.toNat_mul]; simp; omega
    have e2 : (arr + 8 * j).toNat = arr.toNat + 8 * j.toNat := by rw [plus (by omega), e1]
    have e3 : (w + o).toNat = UInt64.toNat w + o.toNat := plus (by omega)
    exact (wrote64 y (by omega)).r64 (by omega) (by omega)
  have slot0 (y : SvmState) (v j : UInt64) (l' : j.toNat < 21) : (y.writeU64 w v).readU64 (arr + 8 * j) = y.readU64 (arr + 8 * j) :=
    by
    have z := slot y 0 v j (by decide) l'
    rwa [UInt64.add_zero] at z
  rw [slot _ _ _ 15 (by decide) (by decide), slot0 _ _ 15 (by decide), slot _ _ _ 20 (by decide) (by decide), slot _ _ _ 20 (by
    decide) (by decide), slot _ _ _ 20 (by decide) (by decide), slot0 _ _ 20 (by decide), rc 11 (by decide), rc 15 (by decide),
    rc 20 (by decide)] at h
  obtain ⟨wr, m1, m2, m3, m4, m5⟩ := five_words (s := c) (way := w) (a := s.readU64 (arr + 8 * 11)) (b := s.readU64 (arr + 8 * 1))
    (c := s.readU64 (arr + 8 * 15)) (d := s.readU64 (arr + 8 * 14)) (e := s.readU64 (arr + 8 * 20)) (by omega)
  generalize ((((c.writeU64 w _).writeU64 (w + Way.pool) _).writeU64 (w + Way.owner) _).writeU64 (w + Way.request) _).writeU64
    (w + Way.lot) _ = e at h wr m1 m2 m3 m4 m5
  have u3 := u2.wrote wr (by omega)
  have re (j : UInt64) (l : j.toNat < 21) := i.same u3.ran j l
  have ie := i.keep u3.ran
  have pe : Party e arr w := ⟨by
    rw [wr.sp, sw]; exact Nat.le_refl _, by omega, m1.trans (re 11 (by decide)).symm, m2.trans (re 1 (by
    decide)).symm, m3.trans (re 15 (by decide)).symm, m4.trans (re 14 (by decide)).symm, m5.trans (re 20 (by decide)).symm⟩
  have q5 := u3.room; have q6 := u3.low
  have last {e' : SvmState} (h : (do
      let clock ← stackAlloc 40
      let priced ← pricesRequest arr (role s arr 14 + 88) clock
      pure (w, role s arr 14 + 88, clock, priced)) e' = .ok (way, r, clock, priced) t) (room : 40 ≤ e'.stackSp.toNat)
      (top : e'.stackSp.toNat < 2 ^ 63) : way = w ∧ r = role s arr 14 + 88 ∧ Uses 40 e' t := by
    obtain ⟨ck, f, al, h⟩ := bind_ok.mp h
    obtain ⟨_, g, pr, h⟩ := bind_ok.mp h
    obtain ⟨q, rfl⟩ := pure_ok.mp h
    simp only [Prod.mk.injEq] at q
    obtain ⟨ec, -, uc⟩ := alloc_ok al (by decide) room
    have n : (40 : UInt64).toNat = 40 := rfl
    exact ⟨q.1, q.2.1, uc.wrote (prices_wrote pr (by omega)) (by omega)⟩
  have request := isReq.same ua (in' 14 (by decide)) (in' 1 (by decide)).1 own
  split at h
  · rename_i yes
    obtain ⟨_, _, l, h⟩ := bind_ok.mp h
    obtain ⟨rfl, q⟩ := acc_ok.mp l
    obtain rfl := q.symm
    obtain ⟨_, f, rs, h⟩ := bind_ok.mp h
    rw [re 20 (by decide)] at rs
    obtain ⟨uf, isRes⟩ := reserved_ok rs (by omega)
    have q7 := uf.room; have q8 := uf.low
    obtain ⟨rfl, rfl, ul⟩ := last h (by omega) (by omega)
    have reserved := isRes.same u3 (in' 20 (by decide)) (in' 1 (by decide)).1 (in' 14 (by decide)).2 own
    refine ⟨rfl, (u3.trans (uf.trans ul)).more (by rw [n40]; decide), ⟨accounts, request, pend, e15, e16, e17, fun _ _ => ⟨by
      rw [ite_eq_left yes] at cnt; exact eq_of_beq cnt, reserved⟩, fun no => absurd (asked.mp yes) no⟩, party_uses pe ie
        (uf.trans ul)⟩
  · rename_i no
    obtain ⟨rfl, rfl, ul⟩ := last h (by omega) (by omega)
    refine ⟨rfl, (u3.trans ul).more (by rw [n40]; decide), ⟨accounts, request, pend, e15, e16, e17, fun y y' => absurd (asked.mpr
      ⟨y, y'⟩) no, fun _ => by rw [ite_eq_right no] at cnt; exact eq_of_beq cnt⟩, party_uses pe ie ul⟩

end PerpUpG0004.LpRequestSteps
