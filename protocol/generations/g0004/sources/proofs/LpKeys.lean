/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Which accounts the LP instructions let their orders write, by key. An accepted run has compared the key of every account of the
  pool, market and vault that an order may write with the pool record or with a constant of the program, or the account signs. An
  account of a user is written only if the program has found that its authority is the user or the treasury. The history needs this
  to tell the release escrow from all of them without a premise about each account of each instruction.
-/
import PerpUpG0004.LpDeposited
import PerpUpG0004.LpAsked

set_option autoImplicit false

namespace PerpUpG0004.LpKeys

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls PerpUpG0004.LpFeesSettled PerpUpG0004.LpCohortCalls PerpUpG0004.LpPassing
open PerpUpG0004.LpCollected (role)
open PerpUpG0004.LpBank (nameOf recorded)
open PerpUpG0004.LpTerminal (behind)

/-- The vault of Core, a constant of the program. -/
def vault : Pubkey := ⟨VAULT_0, VAULT_1, VAULT_2, VAULT_3⟩

/-- The key `k` stands in the pool record with its data at `q`, or it is that of the vault. -/
def Named (s : SvmState) (q : UInt64) (k : Pubkey) : Prop := (∃ o ∈ recorded, k = readPubkey s (q + o)) ∨ k = vault

/-- What a run knows of the key of the account at position `j`; the pool is at position `p`. -/
def Bound (s : SvmState) (arr p j : UInt64) : Prop :=
  Named s (role s arr p + 88) (nameOf s arr j) ∨ s.readU8 (role s arr j + 1) ≠ 0

/-- `o` is the treasury, signs the instruction, or is the user that a request of the Wrapper names. -/
def Person (s : SvmState) (arr program : UInt64) (n : Nat) (o : Pubkey) : Prop :=
  o = treasury ∨ ∃ k : UInt64, k.toNat < n ∧ (s.readU8 (role s arr k + 1) ≠ 0 ∧ o = nameOf s arr k ∨
    readPubkey s (role s arr k + 40) = readPubkey s program ∧ s.readU64 (role s arr k + 88) = requestMagic ∧
      o = readPubkey s (role s arr k + 88 + Req.user))

section
variable {arr program data count : UInt64} {s t z : SvmState} {n k : Nat}

theorem Person.signs {j : UInt64} (l : j.toNat < n) (h : s.readU8 (role s arr j + 1) ≠ 0) :
    Person s arr program n (nameOf s arr j) :=
  .inr ⟨j, l, .inl ⟨h, rfl⟩⟩

theorem top_of (i : Input s arr n) (some : 0 < n) : s.stackSp.toNat < ACC_MEM_LO.toNat := by
  have h1 := i.low; have h2 := i.high
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  omega

/-- What a later state says of a key, before anything but stack was written, the entry says too. -/
theorem Named.back (i : Input s arr n) (u : Uses k s z) {p j : UInt64} (lp : p.toNat < n) (lj : j.toNat < n) {x : UInt64}
    (e : x = role s arr j) (h : Named z (role s arr p + 88) (readPubkey z (x + 8))) :
    Named s (role s arr p + 88) (nameOf s arr j) := by
  have top := top_of i (Nat.zero_lt_of_lt lp)
  rw [e, u.name (near (i.acc j lj) top).1 (by decide)] at h
  refine h.imp (fun ⟨o, m, q⟩ => ⟨o, m, q.trans (u.name (near (i.acc p lp) top).2 ?_)⟩) id
  simp only [recorded, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ### The checks of the block -/

theorem payment_named {block p : UInt64} {u : Unit} (h : paymentBindings block p program s = .ok u t) (b : Block s block)
    (room : 184 ≤ s.stackSp.toNat) (pool : Near s p) :
    Named s p (readPubkey s (acct s block Blk.feeEscrow + 8)) ∧ Named s p (readPubkey s (acct s block Blk.vault + 8)) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by have := b.low; have := b.high; omega
  steps [paymentBindings, acc_ok, keyAt, key_ok, requireQuoteMint, requireTokenProgram, requireCore, is_ok] at h
  obtain ⟨_, v, d, -, fee, -, safe, -⟩ := h
  have us := address_uses d room
  have name (i : UInt64) (m : i ∈ used) : readPubkey v (v.readU64 (block + 8 * i) + 8) = readPubkey s (acct s block i + 8) := by
    rw [b.same us.ran (used_small i m)]
    exact us.name (near (b.acc i m) top).1 (by decide)
  exact ⟨.inl ⟨Pool.feeEscrow, by simp [recorded], (name _ (by decide)).symm.trans (fee.trans (us.name pool (by decide)))⟩,
    .inr ((name _ (by decide)).symm.trans (of_decide_eq_true safe))⟩

theorem market_named {block p : UInt64} {u : Unit} (h : marketBindings block p s = .ok u t) :
    Named s p (readPubkey s (acct s block Blk.market + 8)) ∧ Named s p (readPubkey s (acct s block Blk.portfolio + 8)) := by
  steps [marketBindings, acc_ok, key_ok] at h
  exact ⟨.inl ⟨Pool.market, by simp [recorded], h.1⟩, .inl ⟨Pool.portfolio, by simp [recorded], h.2.1⟩⟩

/-- Share mint, market, portfolio, fee escrow and vault. -/
theorem block_named {block p : UInt64} {u : Unit} (h : blockBindings block p program s = .ok u t) (b : Block s block)
    (room : 184 ≤ s.stackSp.toNat) (pool : Near s p) :
    ∀ i ∈ [Blk.shareMint, Blk.market, Blk.portfolio, Blk.feeEscrow, Blk.vault], Named s p (readPubkey s (acct s block i + 8)) := by
  unfold blockBindings at h
  obtain ⟨_, _, k1, h⟩ := bind_ok.mp (past_acc h)
  obtain ⟨share, e⟩ := key_ok.mp k1
  rw [e] at h
  obtain ⟨_, _, mk, h⟩ := bind_ok.mp h
  have two := market_named mk
  rw [market_same mk] at h
  obtain ⟨_, _, pb, h⟩ := bind_ok.mp (past_key (past_acc h))
  have more := payment_named pb b room pool
  intro i m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl
  · exact .inl ⟨Pool.shareMint, by simp [recorded], share⟩
  · exact two.1
  · exact two.2
  · exact more.1
  · exact more.2

/-- The same of the block behind the first account, with the pool at position 1. -/
theorem behind_named {u : Unit} (i : Input s arr n) (big : 13 < n) (us : Uses k s z) (room : 184 ≤ z.stackSp.toNat)
    (h : blockBindings (arr + 8) (role s arr 1 + 88) program z = .ok u t) :
    ∀ j ∈ [(2 : UInt64), 3, 4, 7, 9], Bound s arr 1 j := by
  have top := top_of i (by omega)
  have one : (1 : UInt64).toNat = 1 := rfl
  have pool := (near (i.acc 1 (by omega)) top).2
  have all := block_named h ((block_of i big).keep us.ran) room ⟨Nat.le_trans us.low pool.1, pool.2⟩
  have go (x j : UInt64) (e : x + 1 = j) (l : j.toNat < n) (m : x ∈ [Blk.shareMint, Blk.market, Blk.portfolio, Blk.feeEscrow,
      Blk.vault]) : Bound s arr 1 j :=
    .inl (Named.back i us (by omega) l (by rw [acct_role, e]; exact i.same us.ran j l) (all x m))
  intro j m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl
  · exact go 1 2 (by decide) (Nat.lt_of_lt_of_le (by decide) big) (by simp)
  · exact go 2 3 (by decide) (Nat.lt_of_lt_of_le (by decide) big) (by simp)
  · exact go 3 4 (by decide) (Nat.lt_of_lt_of_le (by decide) big) (by simp)
  · exact go 6 7 (by decide) (Nat.lt_of_lt_of_le (by decide) big) (by simp)
  · exact go 8 9 (by decide) (Nat.lt_of_lt_of_le (by decide) big) (by simp)

/-! ### One instruction after the other -/

/-- `settleLocked`: the payer signs, and market, portfolio, fee escrow and vault are bound. The release escrow, account 14, has the
    key that the pool records for it (`LpCohortCalls.Settler`). -/
theorem settle_bound (i : Input s arr 17) (stack : 4096 ≤ s.stackSp.toNat) (run : settleLocked arr data program s = .ok () t) :
    ∀ j ∈ [(0 : UInt64), 3, 4, 7, 9], Bound s arr 1 j := by
  unfold settleLocked at run
  obtain ⟨_, _, ck, -⟩ := bind_ok.mp run
  steps [checkSettleAccounts, acc_ok, signed_ok, keyAt] at ck
  obtain ⟨signed, _, _, w1, _, _, bw, _, _, w2, _, _, w3, _, _, pl, _, _, bb, -⟩ := ck
  obtain rfl := writes_ok w1
  obtain rfl := block_writable bw
  obtain rfl := writes_ok w2
  obtain rfl := writes_ok w3
  obtain ⟨rfl, u1, -⟩ := pool_ok pl (by omega)
  have all := behind_named i (by decide) u1 (by have := u1.room; omega) bb
  intro j m
  rcases List.mem_cons.mp m with rfl | m
  · exact .inr signed
  · exact all j (.tail _ m)

theorem fees_bound (i : Input s arr 10) (stack : 4096 ≤ s.stackSp.toNat) (run : settleFeesAlone arr program s = .ok () t) :
    ∀ j ∈ [(1 : UInt64), 2, 4, 6], Bound s arr 0 j := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top := top_of i (by omega)
  have size : Blk.size.toNat = 104 := rfl
  unfold settleFeesAlone at run
  obtain ⟨b, s0, al, run⟩ := bind_ok.mp run
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) (by omega)
  rw [size] at e us
  obtain ⟨z, ⟨u1, sz, -, words⟩, go1⟩ := filled i e sp us (setting_ok al) run
  obtain ⟨_, z1, pl, go2⟩ := bind_ok.mp go1
  have r1 := u1.room; have r1' := u1.low
  obtain ⟨rfl, u2, -⟩ := pool_ok pl (by omega)
  have u := u1.trans u2
  have r2 := u2.room; have r2' := u2.low
  have sz' := congrArg UInt64.toNat sz
  obtain ⟨_, z2, mb, go3⟩ := bind_ok.mp go2
  have two := market_named mb
  rw [market_same mb] at go3
  obtain ⟨_, _, pb, -⟩ := bind_ok.mp go3
  have slotOf (o j : UInt64) (m : (o, j) ∈ places) (l : o.toNat ≤ 96) : z1.readU64 (b + o) = role s arr j := by
    have : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
    exact (u2.r64 (by omega) (by omega)).trans (words (o, j) m)
  have b2 : acct z1 b Blk.market = role s arr 1 := slotOf 16 1 (by decide) (by decide)
  have b3 : acct z1 b Blk.portfolio = role s arr 2 := slotOf 24 2 (by decide) (by decide)
  have b6 : acct z1 b Blk.feeEscrow = role s arr 4 := slotOf 48 4 (by decide) (by decide)
  have b8 : acct z1 b Blk.vault = role s arr 6 := slotOf 64 6 (by decide) (by decide)
  have all : ∀ x ∈ used, ∃ j : UInt64, j.toNat < 10 ∧ acct z1 b x = role s arr j := by
    intro x m
    simp only [used, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, slotOf 0 0 (by decide) (by decide)⟩
    · exact ⟨1, by decide, b2⟩
    · exact ⟨2, by decide, b3⟩
    · exact ⟨3, by decide, slotOf 40 3 (by decide) (by decide)⟩
    · exact ⟨4, by decide, b6⟩
    · exact ⟨5, by decide, slotOf 56 5 (by decide) (by decide)⟩
    · exact ⟨6, by decide, b8⟩
    · exact ⟨7, by decide, slotOf 72 7 (by decide) (by decide)⟩
    · exact ⟨8, by decide, slotOf 80 8 (by decide) (by decide)⟩
    · exact ⟨9, by decide, slotOf 88 9 (by decide) (by decide)⟩
  have block : Block z1 b := ⟨by omega, by omega, fun x m => by obtain ⟨j, l, q⟩ := all x m; rw [q]; exact i.acc j l,
    fun x m y m' => by
      obtain ⟨j, l, q⟩ := all x m
      obtain ⟨j', l', q'⟩ := all y m'
      rw [q, q']; exact i.apart j j' l l'⟩
  have pool := (near (i.acc 0 (by decide)) top).2
  have more := payment_named pb block (by omega) ⟨Nat.le_trans u.low pool.1, pool.2⟩
  intro j m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl
  · exact .inl (Named.back i u (by decide) (by decide) b2 two.1)
  · exact .inl (Named.back i u (by decide) (by decide) b3 two.2)
  · exact .inl (Named.back i u (by decide) (by decide) b6 more.1)
  · exact .inl (Named.back i u (by decide) (by decide) b8 more.2)

theorem claim_bound (i : Input s arr 5) (stack : 4096 ≤ s.stackSp.toNat) (run : claimFees arr program s = .ok () t) :
    ∀ j ∈ [(1 : UInt64)], Bound s arr 0 j := by
  unfold claimFees at run
  have a0 := past_acc run
  have a1 := past_acc a0
  have a2 := past_acc a1
  have a3 := past_acc a2
  have a4 := past_acc a3
  have go0 := past_writable <| past_writable <| past_writable a4
  obtain ⟨_, z1, pl, go1⟩ := bind_ok.mp go0
  obtain ⟨rfl, u1, -⟩ := pool_ok pl (by omega)
  obtain ⟨_, _, k1, -⟩ := bind_ok.mp go1
  intro j m
  obtain rfl := List.mem_singleton.mp m
  exact .inl (Named.back i u1 (by decide) (by decide) rfl (.inl ⟨Pool.feeEscrow, by simp [recorded], (key_ok.mp k1).1⟩))

theorem collect_bound (i : Input s arr 10) (stack : 4096 ≤ s.stackSp.toNat) (run : collectRequest arr program s = .ok () t) :
    s.readU8 (role s arr 0 + 1) ≠ 0 ∧ ∀ j ∈ [(3 : UInt64), 4], Bound s arr 1 j := by
  unfold collectRequest at run
  have a0 := past_acc run
  have a1 := past_acc a0
  have a2 := past_acc a1
  obtain ⟨_, s1, sg, a3⟩ := bind_ok.mp a2
  obtain ⟨signed, e⟩ := signed_ok.mp sg
  rw [e] at a3
  have a4 := past_writable <| past_writable <| past_writable a3
  have a5 := past_writable (past_acc a4)
  have a6 := past_writable (past_acc a5)
  have a7 := past_acc a6
  have a8 := past_destination (past_acc a7)
  have a9 := past_acc a8
  have b0 := past_destination (past_acc a9)
  obtain ⟨_, z1, pl, b1⟩ := bind_ok.mp b0
  obtain ⟨rfl, u1, -⟩ := pool_ok pl (by omega)
  obtain ⟨_, _, ca, -⟩ := bind_ok.mp b1
  unfold collectAccounts at ca
  obtain ⟨_, _, k3, ca⟩ := bind_ok.mp (past_acc ca)
  obtain ⟨third, e⟩ := key_ok.mp k3
  rw [e] at ca
  obtain ⟨_, _, k4, -⟩ := bind_ok.mp (past_acc ca)
  refine ⟨signed, fun j m => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · exact .inl (Named.back i u1 (by decide) (by decide) (i.same u1.ran 3 (by decide))
      (.inl ⟨Pool.depositEscrow, by simp [recorded], third⟩))
  · exact .inl (Named.back i u1 (by decide) (by decide) (i.same u1.ran 4 (by decide))
      (.inl ⟨Pool.shareEscrow, by simp [recorded], (key_ok.mp k4).1⟩))

/-- `CancelLpRequest` has compared the escrow with the pool record, and the account at position 6 is the user that the request
    names. -/
theorem cancel_bound (i : Input s arr 12) (stack : 4096 ≤ s.stackSp.toNat) (run : cancelLpRequest arr program count s = .ok () t) :
    nameOf s arr 6 = readPubkey s (role s arr 5 + 88 + Req.user) ∧ ∀ j ∈ [(7 : UInt64)], Bound s arr 1 j := by
  have top := top_of i (by omega)
  unfold cancelLpRequest at run
  obtain ⟨_, z1, ac, a1⟩ := bind_ok.mp run
  obtain ⟨rfl, u1, -⟩ := LpCancelled.accounts_ok ac (by omega)
  have q1 := u1.room; have q1' := u1.low
  have a2 := past_acc a1
  rw [i.same u1.ran 1 (by decide)] at a2
  have a3 := past_acc a2
  rw [i.same u1.ran 5 (by decide)] at a3
  obtain ⟨_, z2, rq, a4⟩ := bind_ok.mp a3
  have n5 := (near (i.acc 5 (by decide)) top).2
  obtain ⟨rfl, u2, -⟩ := LpRequestSteps.request_ok rq (by omega) ⟨Nat.le_trans q1' n5.1, n5.2⟩
  have u := u1.trans u2
  have a5 := (past_require (past_byte a4)).2
  obtain ⟨_, _, lt, a6⟩ := bind_ok.mp a5
  obtain ⟨rfl, -⟩ := LpRequestSteps.lot_asked lt
  obtain ⟨_, _, k6, a8⟩ := bind_ok.mp (past_acc (past_require a6).2)
  obtain ⟨user, e⟩ := key_ok.mp k6
  rw [e] at a8
  rw [i.same u.ran 6 (by decide), u.name (near (i.acc 6 (by decide)) top).1 (by decide), u.name n5 (by decide)] at user
  obtain ⟨_, _, ast, -⟩ := bind_ok.mp a8
  refine ⟨user, fun j m => ?_⟩
  obtain rfl := List.mem_singleton.mp m
  unfold checkCancelAsset at ast
  have ast := past_byte ast
  split at ast
  · obtain ⟨_, _, k7, -⟩ := bind_ok.mp (past_acc ast)
    exact .inl (Named.back i u (by decide) (by decide) (i.same u.ran 7 (by decide))
      (.inl ⟨Pool.depositEscrow, by simp [recorded], (key_ok.mp k7).1⟩))
  · obtain ⟨_, _, k7, -⟩ := bind_ok.mp (past_acc ast)
    exact .inl (Named.back i u (by decide) (by decide) (i.same u.ran 7 (by decide))
      (.inl ⟨Pool.shareEscrow, by simp [recorded], (key_ok.mp k7).1⟩))

theorem terminal_bound (i : Input s arr 16) (stack : 4096 ≤ s.stackSp.toNat) (run : redeemResolved arr data program s = .ok () t) :
    s.readU8 (role s arr 0 + 1) ≠ 0 ∧ ∀ j ∈ [(2 : UInt64), 3, 4, 7, 9], Bound s arr 1 j := by
  unfold redeemResolved checkRedeemer at run
  obtain ⟨_, _, ck, -⟩ := bind_ok.mp run
  obtain ⟨_, _, sg, a1⟩ := bind_ok.mp (past_acc ck)
  obtain ⟨signed, e⟩ := signed_ok.mp sg
  rw [e] at a1
  obtain ⟨_, _, bw, a4⟩ := bind_ok.mp (past_writable (past_acc a1))
  rw [block_writable bw] at a4
  have a8 := past_writable (past_acc (past_writable (past_acc a4)))
  obtain ⟨_, z1, pl, b1⟩ := bind_ok.mp (past_acc a8)
  obtain ⟨rfl, u1, -⟩ := pool_ok pl (by omega)
  obtain ⟨_, _, bb, -⟩ := bind_ok.mp b1
  exact ⟨signed, behind_named i (by decide) u1 (by have := u1.room; omega) bb⟩

theorem orphan_bound (i : Input s arr 13) (stack : 4096 ≤ s.stackSp.toNat) (run : recoverOrphan arr program s = .ok () t) :
    ∀ j ∈ [(2 : UInt64), 3, 6, 8], Bound s arr 0 j := by
  unfold recoverOrphan at run
  obtain ⟨v, s0, al, a1⟩ := bind_ok.mp run
  obtain ⟨-, -, us⟩ := alloc_ok al (by decide) (by change 72 ≤ _; omega)
  have n72 : PoolVal.block.toNat = 72 := rfl
  have q0 := us.room
  obtain ⟨_, _, bw, a2⟩ := bind_ok.mp a1
  obtain rfl := (block_writable bw).symm
  have a3 := past_acc a2
  rw [i.same us.ran 0 (by decide)] at a3
  obtain ⟨_, z1, pl, a4⟩ := bind_ok.mp a3
  obtain ⟨rfl, u1, -⟩ := pool_ok pl (by omega)
  have q1 := u1.room
  have u := us.trans u1
  obtain ⟨_, _, bb, -⟩ := bind_ok.mp a4
  have pool := (near (i.acc 0 (by decide)) (top_of i (by decide))).2
  have all := block_named bb (LpTerminal.block_of (i.keep u.ran)) (by omega) ⟨Nat.le_trans u.low pool.1, pool.2⟩
  intro j m
  have l : j.toNat < 13 := LpTerminal.small rfl j m
  refine .inl (Named.back i u (by decide) l (i.same u.ran j l) (all j ?_))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢
  exact .inr m

/-- The user who asks signs. -/
theorem asker_signs {u : Unit} (h : checkAsker arr s = .ok u t) : s.readU8 (role s arr 0 + 1) ≠ 0 := by
  unfold checkAsker at h
  obtain ⟨_, _, g, -⟩ := bind_ok.mp (past_acc h)
  exact (signed_ok.mp g).1

theorem asked_bound (i : Input s arr 11) {o : UInt64} (m : o ∈ recorded) (us : Uses k s z)
    (signed : s.readU8 (role s arr 0 + 1) ≠ 0) (e : nameOf z arr 3 = readPubkey z (role s arr 1 + 88 + o)) :
    s.readU8 (role s arr 0 + 1) ≠ 0 ∧ ∀ j ∈ [(0 : UInt64), 3], Bound s arr 1 j := by
  refine ⟨signed, fun j m' => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m'
  rcases m' with rfl | rfl
  · exact .inr signed
  · exact .inl (Named.back i us (by decide) (by decide) (i.same us.ran 3 (by decide)) (.inl ⟨o, m, e⟩))

theorem deposit_bound (i : Input s arr 11) (stack : 4096 ≤ s.stackSp.toNat) (run : requestDeposit arr data program s = .ok () t) :
    s.readU8 (role s arr 0 + 1) ≠ 0 ∧ ∀ j ∈ [(0 : UInt64), 3], Bound s arr 1 j := by
  rw [LpAsked.deposit_split] at run
  obtain ⟨_, _, c1, run⟩ := bind_ok.mp run
  have signed := asker_signs c1
  obtain rfl := (LpAsked.asker_ok c1).symm
  obtain ⟨p, z, c2, run⟩ := bind_ok.mp (past_acc run)
  obtain ⟨rfl, us, -⟩ := pool_ok c2 (by omega)
  obtain ⟨_, _, c3, -⟩ := bind_ok.mp run
  exact asked_bound i (by simp [recorded]) us signed (LpAsked.deposit_checked c3).2.2.2

theorem redeem_bound (i : Input s arr 11) (stack : 4096 ≤ s.stackSp.toNat) (run : requestRedeem arr data program s = .ok () t) :
    s.readU8 (role s arr 0 + 1) ≠ 0 ∧ ∀ j ∈ [(0 : UInt64), 3], Bound s arr 1 j := by
  rw [LpAsked.redeem_split] at run
  obtain ⟨_, _, c1, run⟩ := bind_ok.mp (past_byte run)
  have signed := asker_signs c1
  obtain rfl := (LpAsked.asker_ok c1).symm
  obtain ⟨_, _, c2, run⟩ := bind_ok.mp run
  obtain rfl := (LpAsked.asker_lot c2).symm
  unfold LpAsked.redeemRest at run
  obtain ⟨p, z, c2, run⟩ := bind_ok.mp (past_acc run)
  obtain ⟨rfl, us, -⟩ := pool_ok c2 (by omega)
  obtain ⟨_, _, c3, -⟩ := bind_ok.mp run
  exact asked_bound i (by simp [recorded]) us signed (LpAsked.redeem_checked c3).2.2.2

/-- `ExecuteLpRequest`, for a request of either kind. -/
theorem execute_bound (i : Input s arr 21) (stack : 4096 ≤ s.stackSp.toNat)
    (own : Near s program) (run : executeLpRequest arr program count s = .ok () t) :
    Person s arr program 21 (nameOf s arr 15) ∧ ∀ j ∈ [(2 : UInt64), 3, 4, 7, 9, 18, 19], Bound s arr 1 j := by
  have c : LpRequestSteps.Checked s arr program count := by
    have go := run
    rw [LpRequestSteps.request_split] at go
    obtain ⟨⟨_, _, _, _⟩, _, op, -⟩ := bind_ok.mp go
    exact (LpRequestSteps.opened_ok op i stack own).2.2.1
  refine ⟨.inr ⟨14, by decide, .inr ⟨c.request.owner, c.request.mark, c.owner⟩⟩, ?_⟩
  have five : ∀ j ∈ [(2 : UInt64), 3, 4, 7, 9], Bound s arr 1 j := by
    unfold executeLpRequest checkExecution at run
    obtain ⟨_, _, ck, -⟩ := bind_ok.mp run
    obtain ⟨_, _, sg, a1⟩ := bind_ok.mp (past_acc ck)
    rw [(signed_ok.mp sg).2] at a1
    obtain ⟨_, _, bw, a4⟩ := bind_ok.mp (past_writable (past_acc a1))
    rw [block_writable bw] at a4
    have a5 := past_writable (past_acc (past_writable (past_acc (past_writable (past_acc a4)))))
    have a6 := past_writable (past_acc (past_writable (past_acc (past_writable (past_acc a5)))))
    have a7 : ∃ z u, lpPool (role s arr 1) program s = .ok (role s arr 1 + 88) z ∧ Uses 184 s z ∧
        blockBindings (arr + 8) (role s arr 1 + 88) program z = .ok () u := by
      split at a6
      · obtain ⟨_, z1, pl, b1⟩ := bind_ok.mp (past_acc (past_writable (past_acc a6)))
        obtain ⟨rfl, u1, -⟩ := pool_ok pl (by omega)
        obtain ⟨_, _, bb, -⟩ := bind_ok.mp b1
        exact ⟨_, _, pl, u1, bb⟩
      · obtain ⟨_, z1, pl, b1⟩ := bind_ok.mp (past_acc a6)
        obtain ⟨rfl, u1, -⟩ := pool_ok pl (by omega)
        obtain ⟨_, _, bb, -⟩ := bind_ok.mp b1
        exact ⟨_, _, pl, u1, bb⟩
    obtain ⟨_, _, -, u1, bb⟩ := a7
    exact behind_named i (by decide) u1 (by have := u1.room; omega) bb
  intro j m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact five _ (by simp)
  · exact five _ (by simp)
  · exact five _ (by simp)
  · exact five _ (by simp)
  · exact five _ (by simp)
  · exact .inl (.inl ⟨Pool.depositEscrow, by simp [recorded], c.accounts.deposits⟩)
  · exact .inl (.inl ⟨Pool.shareEscrow, by simp [recorded], c.accounts.shares⟩)
end

end PerpUpG0004.LpKeys
