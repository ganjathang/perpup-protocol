/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What `Wrapper.executeLpRequest` checks and writes before it prices a request or returns it: the marks of the pool and
  the request, the keys that the pool and the request record, and the four words for the end of the request.
-/
import PerpUpG0004.LpExecuted

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.LpRequestSteps

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls
open PerpUpG0004.LpFeesSettled PerpUpG0004.LpCreated PerpUpG0004.LpPoolBlock PerpUpG0004.LpStages
open PerpUpG0004.LpRedeemSteps PerpUpG0004.LpRedeemed
open PerpUpG0004.LpAccounts (role)

instance (a b c : UInt64) (n : UInt32) : Silent (requestSeeds a b c n) := by silent [requestSeeds]
instance (a b c : UInt64) : Silent (lpRequest a b c) := by silent [lpRequest]
instance (a b : UInt64) : Silent (checkExecution a b) := by silent [checkExecution]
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

/-! ### The accounts -/

/-- What is stated of the keys that `checkExecution` checks: share mint, market, portfolio, deposit escrow and share escrow, which
    the pool records, and those of fixed programs and the quote mint. The program also checks the price account and the fee
    escrow, which are not part of it. -/
structure ExecutionAccounts (s : SvmState) (program : UInt64) (a : UInt64 → UInt64) : Prop where
  signed : s.readU8 (a 0 + 1) ≠ 0
  pool : IsPool s (a 1) program
  share : readPubkey s (a 2 + 8) = readPubkey s (a 1 + 88 + Pool.shareMint)
  market : readPubkey s (a 3 + 8) = readPubkey s (a 1 + 88 + Pool.market)
  portfolio : readPubkey s (a 4 + 8) = readPubkey s (a 1 + 88 + Pool.portfolio)
  quote : readPubkey s (a 10 + 8) = quoteMint
  token : readPubkey s (a 11 + 8) = tokenProgram
  core : readPubkey s (a 12 + 8) = coreProgram
  deposits : readPubkey s (a 17 + 8) = readPubkey s (a 1 + 88 + Pool.depositEscrow)
  shares : readPubkey s (a 18 + 8) = readPubkey s (a 1 + 88 + Pool.shareEscrow)

theorem executor_ok {arr program : UInt64} {u : Unit} {s t : SvmState} (h : checkExecution arr program s = .ok u t)
    (i : Input s arr 19) (room : 4096 ≤ s.stackSp.toNat) : Uses 368 s t ∧ ExecutionAccounts s program (role s arr) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have in' (k : UInt64) (l : k.toNat < 19) : Near s (role s arr k) ∧ Near s (role s arr k + 88) := near (i.acc k l) top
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
  obtain ⟨_, _, pl, _, _, bb, _, _, k1, k2⟩ := h
  obtain ⟨rfl, u1, isPool⟩ := pool_ok pl (by omega)
  obtain ⟨u2, share, quote, token, market, portfolio, core⟩ := bindings_ok bb ((block_of i (by decide)).keep u1.ran) (by
    have := u1.room; omega)
  have u := u1.trans u2
  obtain ⟨e18, ek⟩ := key_ok.mp k1
  obtain rfl := ek.symm
  obtain ⟨e19, ek⟩ := key_ok.mp k2
  obtain rfl := ek.symm
  have at1 (j : UInt64) (l : j.toNat < 19) := i.same u1.ran j l
  have at2 (j : UInt64) (l : j.toNat < 19) := i.same u.ran j l
  have nm (j : UInt64) (l : j.toNat < 19) := u1.name (in' j l).1 (o := 8) (by decide)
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
  · rw [at2 17 (by decide), u.name (in' 17 (by decide)).1 (by decide), u.name pn (by decide)] at e18; exact e18
  · rw [at2 18 (by decide), u.name (in' 18 (by decide)).1 (by decide), u.name pn (by decide)] at e19; exact e19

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

/-- The answer 0 of `knownMarket` means that the byte of the status in the market's account is 0, which is Active. -/
theorem active_ok {m p v : UInt64} {s t : SvmState} (h : knownMarket m p s = .ok v t) (z : v = 0) :
    s.readU8 (m + 88 + Mkt.status) = 0 := by
  have none {w : UInt64} {x y : SvmState} (h : (pure w : SolanaM UInt64) x = .ok 0 y) (n : w ≠ 0) : False :=
    n (pure_ok.mp h).1.symm
  subst z
  unfold knownMarket at h
  obtain ⟨status, x, ms, h⟩ := bind_ok.mp h
  obtain ⟨_, y, _, h⟩ := bind_ok.mp h
  obtain rfl := (pure_ok.mp h).1
  unfold marketStatus at ms
  obtain ⟨_, _, l, ms⟩ := bind_ok.mp ms
  obtain rfl := (reads l).symm
  split at ms
  · exact (none ms (by decide)).elim
  obtain ⟨_, _, l, ms⟩ := bind_ok.mp ms
  obtain rfl := (reads l).symm
  split at ms
  · exact (none ms (by decide)).elim
  obtain ⟨_, _, l, ms⟩ := bind_ok.mp ms
  obtain rfl := (reads l).symm
  split at ms
  · exact (none ms (by decide)).elim
  split at ms
  · exact (none ms (by decide)).elim
  obtain ⟨_, _, l, ms⟩ := bind_ok.mp ms
  obtain rfl := (reads l).symm
  split at ms
  · exact (none ms (by decide)).elim
  obtain ⟨_, _, l, ms⟩ := bind_ok.mp ms
  obtain rfl := (reads l).symm
  obtain ⟨_, _, l, ms⟩ := bind_ok.mp ms
  obtain rfl := (reads l).symm
  split at ms
  · exact (none ms (by decide)).elim
  obtain ⟨b, _, l, ms⟩ := bind_ok.mp ms
  obtain ⟨rfl, rfl⟩ := load8_ok.mp l
  split at ms
  · exact (none ms (by decide)).elim
  have e := (pure_ok.mp ms).1.symm
  change UInt8.toUInt64 (SvmState.readU8 _ (m + 88 + Mkt.status)) = 0 at e
  exact UInt8.toNat_inj.mp (by simpa using congrArg UInt64.toNat e)

/-- **When a request is priced**: the market is Active, and fewer than 1,500 slots have passed since the request, by the slot that
    the runtime writes to `clock` in the state `x`. -/
theorem prices_timely {arr r clock : UInt64} {s t : SvmState} (h : pricesRequest arr r clock s = .ok true t)
    (w : clock.toNat + 40 < 2 ^ 64) (far : clock.toNat + 40 ≤ r.toNat) (top : r.toNat + 4096 < 2 ^ 64) :
    s.readU8 (role s arr 3 + 88 + Mkt.status) = 0 ∧
      (t.readU64 clock).toNat < (s.readU64 (r + Req.requestSlot)).toNat + 1500 := by
  unfold pricesRequest at h
  obtain ⟨m, _, l, h⟩ := bind_ok.mp h
  obtain ⟨rfl, back⟩ := acc_ok.mp l
  obtain rfl := back.symm
  obtain ⟨p, _, l, h⟩ := bind_ok.mp h
  obtain rfl := (reads l).symm
  obtain ⟨v, _, l, h⟩ := bind_ok.mp h
  have active := active_ok l
  obtain rfl := (reads l).symm
  split at h
  · exact absurd (pure_ok.mp h).1 (by decide)
  rename_i z
  refine ⟨active (by simpa using z), ?_⟩
  obtain ⟨_, x, rc, h⟩ := bind_ok.mp h
  have wrote : Wrote clock.toNat 40 s x := by
    steps [readClock] at rc
    obtain ⟨_, _, ck, -, -, rfl⟩ := rc
    exact clock_wrote ck w
  obtain ⟨now, _, l, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := load64_ok.mp l
  obtain ⟨since, _, l, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := load64_ok.mp l
  obtain ⟨q, rfl⟩ := pure_ok.mp h
  have n : Req.requestSlot.toNat ≤ 512 := by decide
  have e : (r + Req.requestSlot).toNat = r.toNat + Req.requestSlot.toNat := plus (by omega)
  have slot : SvmState.readU64 _ (r + Req.requestSlot) = s.readU64 (r + Req.requestSlot) := wrote.r64 (by omega) (by omega)
  rw [slot, UInt64.add_zero] at q
  have young := of_decide_eq_true ((Bool.and_eq_true _ _).mp q.symm).2
  have lt := UInt64.lt_iff_toNat_lt.mp young
  rw [show Policy.LP_PRICE_WINDOW_SLOTS.toNat = 1500 by decide] at lt
  unfold ageOf at lt
  split at lt
  · rename_i a
    have := UInt64.lt_iff_toNat_lt.mp a
    omega
  · rename_i a
    have a := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp a)
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr a)] at lt
    omega

/-! ### The function up to the decision -/

/-- `Wrapper.executeLpRequest` up to the decision whether the request is priced. It returns the place of the four words for the
    end of the request, that of the request's data, that of the clock, and the decision. -/
def opened (arr program : UInt64) : SolanaM (UInt64 × UInt64 × UInt64 × Bool) := do
  checkExecution arr program
  let pool ← acc arr 1
  let request ← acc arr 13
  let r ← lpRequest request pool program
  SolanaM.require ((← loadU8 r Req.state).toUInt64 == statePending) errNotPending
  requireKey (← acc arr 14) (r + Req.user) errRequest
  requireKey (← acc arr 15) (r + Req.quoteAcc) errRequest
  requireKey (← acc arr 16) (r + Req.shareAcc) errRequest
  let way ← stackAlloc Way.block
  storeU64 way Way.token (← acc arr 11)
  storeU64 way Way.pool pool
  storeU64 way Way.owner (← acc arr 14)
  storeU64 way Way.request request
  let clock ← stackAlloc 40
  let priced ← pricesRequest arr r clock
  return (way, r, clock, priced)

instance (a b : UInt64) : Silent (opened a b) := by silent [opened]

/-- What follows `opened` in the program. -/
theorem request_split (arr program : UInt64) : executeLpRequest arr program = (do
    let x ← opened arr program
    if x.2.2.2 then executePriced arr x.1 x.2.1 x.2.2.1 else returnAsset arr x.1 x.2.1) := by
  unfold executeLpRequest opened priceOrReturn
  simp only [bind_assoc]
  repeat refine congrArg _ (funext fun _ => ?_)
  rfl

/-- What the checks of an accepted run say about the entry `s`: the accounts whose keys the pool records, a pending request to
    this pool, and its owner and the owner's two token accounts by the keys that the request records. -/
structure Checked (s : SvmState) (arr program : UInt64) : Prop where
  accounts : ExecutionAccounts s program (role s arr)
  request : IsRequest s (role s arr 13) (role s arr 1) program
  pending : s.readU8 (role s arr 13 + 88 + Req.state) = 0
  owner : readPubkey s (role s arr 14 + 8) = readPubkey s (role s arr 13 + 88 + Req.user)
  quoteAcc : readPubkey s (role s arr 15 + 8) = readPubkey s (role s arr 13 + 88 + Req.quoteAcc)
  shareAcc : readPubkey s (role s arr 16 + 8) = readPubkey s (role s arr 13 + 88 + Req.shareAcc)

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

/-- The four words at `way`, one after the other. -/
theorem four_words {s : SvmState} {way a b c d : UInt64} (w : way.toNat + 32 < 2 ^ 64) :
    let t := (((s.writeU64 way a).writeU64 (way + Way.pool) b).writeU64 (way + Way.owner) c).writeU64 (way + Way.request) d
    Wrote way.toNat 32 s t ∧ t.readU64 way = a ∧ t.readU64 (way + Way.pool) = b ∧ t.readU64 (way + Way.owner) = c ∧
      t.readU64 (way + Way.request) = d := by
  have o8 : (way + Way.pool).toNat = way.toNat + 8 := plus (n := 8) (by simp; omega)
  have o16 : (way + Way.owner).toNat = way.toNat + 16 := plus (n := 16) (by simp; omega)
  have o24 : (way + Way.request).toNat = way.toNat + 24 := plus (n := 24) (by simp; omega)
  have k (y : SvmState) (p q v : UInt64) (l : p.toNat + 8 < 2 ^ 64) (l' : q.toNat + 8 < 2 ^ 64) (d : q.toNat + 8 ≤ p.toNat ∨
      p.toNat + 8 ≤ q.toNat) : (y.writeU64 p v).readU64 q = y.readU64 q := (wrote64 y l).r64 (by omega) (by omega)
  dsimp only
  refine ⟨(((wrote64 s (by omega)).wide (Nat.le_refl _) (by omega)).also (in64 (o := Way.pool) (by decide) (by omega))).also ((in64
    (o := Way.owner) (by decide) (by omega)).also (in64 (o := Way.request) (by decide) (by omega))), ?_, ?_, ?_,
    SvmState.readU64_writeU64_same ..⟩
  · rw [k _ _ way _ (by omega) (by omega) (by omega), k _ _ way _ (by omega) (by omega) (by omega), k _ _ way _ (by omega) (by
      omega) (by omega), SvmState.readU64_writeU64_same]
  · rw [k _ _ _ _ (by omega) (by omega) (by omega), k _ _ _ _ (by omega) (by omega) (by omega), SvmState.readU64_writeU64_same]
  · rw [k _ _ _ _ (by omega) (by omega) (by omega), SvmState.readU64_writeU64_same]

theorem party_uses {k : Nat} {s t : SvmState} {arr way : UInt64} (p : Party s arr way) (i : Input s arr 19) (u : Uses k s t) :
    Party t arr way := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := p.low; have h2 := p.high; have h3 := i.high; have h4 := u.low
  have w (o : UInt64) (l : o.toNat ≤ 24) : t.readU64 (way + o) = s.readU64 (way + o) := by
    have : (way + o).toNat = way.toNat + o.toNat := plus (by omega)
    exact u.r64 (by omega) (by omega)
  have r (j : UInt64) (l : j.toNat < 19) : role t arr j = role s arr j := i.same u.ran j l
  exact ⟨by omega, h2, (u.r64 (by omega) (by omega)).trans (p.token.trans (r 11 (by decide)).symm),
    (w _ (by decide)).trans (p.pool.trans (r 1 (by decide)).symm), (w _ (by decide)).trans (p.owner.trans (r 14 (by decide)).symm),
    (w _ (by decide)).trans (p.request.trans (r 13 (by decide)).symm)⟩

/-- **The checks.** They write to new stack alone, and leave the four words at `way` for the end of the request. The clock lies in
    the stack that they have taken. -/
theorem opened_all {arr program way r clock : UInt64} {priced : Bool} {s t : SvmState}
    (h : opened arr program s = .ok (way, r, clock, priced) t) (i : Input s arr 19) (room : 4096 ≤ s.stackSp.toNat)
    (own : Near s program) : (r = role s arr 13 + 88 ∧ Uses 912 s t ∧ Checked s arr program ∧ Party t arr way) ∧
      (priced = true → s.readU8 (role s arr 3 + 88 + Mkt.status) = 0 ∧
        (t.readU64 clock).toNat < (s.readU64 (role s arr 13 + 88 + Req.requestSlot)).toNat + 1500) ∧
      t.stackSp.toNat ≤ clock.toNat ∧ clock.toNat + 40 ≤ s.stackSp.toNat := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have in' (k : UInt64) (l : k.toNat < 19) : Near s (role s arr k) ∧ Near s (role s arr k + 88) := near (i.acc k l) top
  unfold opened at h
  obtain ⟨_, a, ch, h⟩ := bind_ok.mp h
  obtain ⟨ua, accounts⟩ := executor_ok ch i room
  have ia := i.keep ua.ran
  have ra (j : UInt64) (l : j.toNat < 19) := i.same ua.ran j l
  have q1 := ua.room; have q2 := ua.low
  steps [acc_ok] at h
  obtain ⟨_, b, rq, wait, _, _, k1, _, _, k2, _, _, k3, w, c, al, h⟩ := h
  rw [ra 13 (by decide), ra 1 (by decide)] at rq h
  obtain ⟨rfl, ub, isReq⟩ := request_ok rq (by omega) (near (i.acc 13 (by decide)) (by omega)).2
  obtain ⟨e15, q⟩ := key_ok.mp k1
  obtain rfl := q.symm
  obtain ⟨e16, q⟩ := key_ok.mp k2
  obtain rfl := q.symm
  obtain ⟨e17, q⟩ := key_ok.mp k3
  obtain rfl := q.symm
  have u := ua.trans ub
  have q3 := u.room; have q4 := u.low
  have rb (j : UInt64) (l : j.toNat < 19) := i.same u.ran j l
  have p14 := in' 13 (by decide)
  rw [rb 14 (by decide), u.name (in' 14 (by decide)).1 (by decide), u.name p14.2 (by decide)] at e15
  rw [rb 15 (by decide), u.name (in' 15 (by decide)).1 (by decide), u.name p14.2 (by decide)] at e16
  rw [rb 16 (by decide), u.name (in' 16 (by decide)).1 (by decide), u.name p14.2 (by decide)] at e17
  rw [u.byte p14.2 (by decide)] at wait
  have pend : s.readU8 (role s arr 13 + 88 + Req.state) = 0 := UInt8.toNat_inj.mp (by
    simpa [statePending] using congrArg UInt64.toNat (eq_of_beq wait))
  obtain ⟨ew, sw, us⟩ := alloc_ok al (by decide) (by change 32 ≤ _; omega)
  have n32 : Way.block.toNat = 32 := rfl
  have u2 := u.trans us
  have rc (j : UInt64) (l : j.toNat < 19) := i.same u2.ran j l
  have slot (y : SvmState) (o v j : UInt64) (l : o.toNat ≤ 24) (l' : j.toNat < 19) : (y.writeU64 (w + o) v).readU64 (arr + 8 * j) =
      y.readU64 (arr + 8 * j) := by
    have e1 : (8 * j).toNat = 8 * j.toNat := by rw [UInt64.toNat_mul]; simp; omega
    have e2 : (arr + 8 * j).toNat = arr.toNat + 8 * j.toNat := by rw [plus (by omega), e1]
    have e3 : (w + o).toNat = UInt64.toNat w + o.toNat := plus (by omega)
    exact (wrote64 y (by omega)).r64 (by omega) (by omega)
  have slot0 (y : SvmState) (v j : UInt64) (l' : j.toNat < 19) : (y.writeU64 w v).readU64 (arr + 8 * j) = y.readU64 (arr + 8 * j) :=
    by
    have z := slot y 0 v j (by decide) l'
    rwa [UInt64.add_zero] at z
  rw [slot _ _ _ 14 (by decide) (by decide), slot0 _ _ 14 (by decide), rc 11 (by decide), rc 14 (by decide)] at h
  obtain ⟨wr, m1, m2, m3, m4⟩ := four_words (s := c) (way := w) (a := s.readU64 (arr + 8 * 11)) (b := s.readU64 (arr + 8 * 1))
    (c := s.readU64 (arr + 8 * 14)) (d := s.readU64 (arr + 8 * 13)) (by omega)
  generalize (((c.writeU64 w _).writeU64 (w + Way.pool) _).writeU64 (w + Way.owner) _).writeU64 (w + Way.request) _ = e
    at h wr m1 m2 m3 m4
  have u3 := u2.wrote wr (by omega)
  have re (j : UInt64) (l : j.toNat < 19) := i.same u3.ran j l
  have ie := i.keep u3.ran
  have pe : Party e arr w := ⟨by
    rw [wr.sp, sw]; exact Nat.le_refl _, by omega, m1.trans (re 11 (by decide)).symm, m2.trans (re 1 (by
    decide)).symm, m3.trans (re 14 (by decide)).symm, m4.trans (re 13 (by decide)).symm⟩
  have q5 := u3.room; have q6 := u3.low
  have request := isReq.same ua (in' 13 (by decide)) (in' 1 (by decide)).1 own
  obtain ⟨ck, f, al2, _, g, pr, q, rfl⟩ := h
  simp only [Prod.mk.injEq] at q
  obtain ⟨ec, sc, uc⟩ := alloc_ok al2 (by decide) (by change 40 ≤ _; omega)
  have n40 : (40 : UInt64).toNat = 40 := rfl
  have wp := prices_wrote pr (by omega)
  have ul : Uses 40 e t := uc.wrote wp (by omega)
  obtain ⟨rfl, rfl, rfl, rfl⟩ := q
  refine ⟨⟨rfl, (u3.trans ul).more (by rw [n32]; decide), ⟨accounts, request, pend, e15, e16, e17⟩, party_uses pe ie ul⟩, ?_,
    by rw [wp.sp, sc]; exact Nat.le_refl _, by omega⟩
  rintro rfl
  have u4 := u3.trans uc
  have n14 : Account (role s arr 13) := i.acc 13 (by decide)
  have e14 : (role s arr 13 + 88).toNat = (role s arr 13).toNat + 88 := plus (by have := n14.2; simp; omega)
  have low := n14.1; have high := n14.2
  obtain ⟨active, young⟩ := prices_timely (r := role s arr 13 + 88) pr (by omega) (by omega) (by omega)
  rw [show role f arr 3 = role s arr 3 from i.same u4.ran 3 (by decide), u4.byte (in' 3 (by decide)).2 (by decide)] at active
  rw [u4.word (in' 13 (by decide)).2 (by decide)] at young
  exact ⟨active, young⟩

theorem opened_ok {arr program way r clock : UInt64} {priced : Bool} {s t : SvmState}
    (h : opened arr program s = .ok (way, r, clock, priced) t) (i : Input s arr 19) (room : 4096 ≤ s.stackSp.toNat)
    (own : Near s program) : r = role s arr 13 + 88 ∧ Uses 912 s t ∧ Checked s arr program ∧ Party t arr way :=
  (opened_all h i room own).1

end PerpUpG0004.LpRequestSteps
