/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  A request to redeem passes its checks: accounts, market, token accounts, clock and the address of the new request. What the
  request is made of stands in a block on the stack afterwards, and no account has been written.
-/
import PerpUpG0004.AddressGoes
import PerpUpG0004.CancelGoes

set_option autoImplicit false

namespace PerpUpG0004.RedeemChecks

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper PerpUpG0004.LpSteps
open PerpUpG0004.LpFeesSettled PerpUpG0004.CheckGoes PerpUpG0004.CancelGoes PerpUpG0004.LpAsked PerpUpG0004.AddressGoes
open PerpUpG0004.LpAccounts (role nameOf)
open PerpUpG0004.LpPoolBlock (coreProgram)

/-! ### Steps that change only memory and stack -/

theorem result_kept {a b : UInt64} {s t : SvmState} {x : UInt64} : ∀ {r : Option (List UInt8 × UInt8)}, applyPdaResult a b s r = .ok x t → Local s t
  | none, h => (SvmStep.ok.inj h).2 ▸ Local.refl s
  | some (digest, bump), h => by
    simp only [applyPdaResult] at h
    split at h
    · exact nomatch h
    · rw [← (SvmStep.ok.inj h).2]
      have w : Local s (s.writeU8 b bump) := rfl
      exact w.trans (bytes_kept digest _ a)

instance (v n g a b : UInt64) : Keeps (sysTryFindProgramAddress v n g a b) := ⟨fun s x t h => by
  unfold sysTryFindProgramAddress at h
  split at h
  · exact nomatch h
  split at h
  · exact nomatch h
  split at h
  · exact (SvmStep.ok.inj h).2 ▸ Local.refl s
  · simp only [tryFindPdaDecoded] at h
    generalize tryFindPda _ _ = r at h
    exact result_kept h⟩
instance (p v : UInt64) : Keeps (rawStoreU64 p v) := ⟨fun _ _ _ h => by cases h; rfl⟩
instance (d p : UInt64) : Keeps (pubkeyCopy d p) := by keeps [pubkeyCopy]
instance (s n g t e : UInt64) : Keeps (canonicalBump s n g t e) := by keeps [canonicalBump]
instance (a : UInt64) : Keeps (absent a) := by keeps [absent, systemKey]
instance (a : UInt64) : Keeps (checkNewRequest a) := by keeps [checkNewRequest]
instance (a : UInt64) : Keeps (askTime a) := by keeps [askTime]
instance (a b c d : UInt64) : Keeps (startAsk a b c d) := by keeps [startAsk]
instance (a b c : UInt64) : Keeps (redeemNotes a b c) := by keeps [redeemNotes]

/-! ### The market and the token accounts -/

/-- The account at `m` is the market of the pool at `pool`, open and Active. -/
structure MarketActive (s : SvmState) (m pool : UInt64) : Prop where
  owner : readPubkey s (m + 40) = coreProgram
  size : s.readU64 (m + 80) = marketSize
  magic : s.readU32 (m + 88) = marketMagic
  dex : readPubkey s (m + 88 + Mkt.dex) = ⟨DEX_0, DEX_1, DEX_2, DEX_3⟩
  id : s.readU64 (m + 88 + Mkt.marketId) = s.readU64 (pool + 88 + Pool.marketId)
  active : s.readU8 (m + 88 + Mkt.status) = 0

theorem active_goes {m pool : UInt64} {s : SvmState} (a : MarketActive s m pool) : marketStatus m (pool + 88) s = .ok 0 s := by
  unfold marketStatus
  refine bind_ok.mpr ⟨true, s, is_ok.mpr ⟨(decide_eq_true a.owner).symm, rfl⟩, ?_⟩
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine bind_ok.mpr ⟨_, s, len_ok.mpr ⟨a.size.symm, rfl⟩, ?_⟩
  rw [ite_eq_right (by decide)]
  refine bind_ok.mpr ⟨_, s, load32_ok.mpr ⟨(show marketMagic = s.readU32 (AccountView.dataPtr m + 0) by rw [UInt64.add_zero]; exact a.magic.symm), rfl⟩, ?_⟩
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  refine bind_ok.mpr ⟨true, s, is_ok.mpr ⟨(decide_eq_true a.dex).symm, rfl⟩, ?_⟩
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine bind_ok.mpr ⟨_, s, load64_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨_, s, load64_ok.mpr ⟨rfl, rfl⟩, ?_⟩⟩
  rw [ite_eq_right (by rw [show AccountView.dataPtr m = m + 88 from rfl, a.id]; simp)]
  exact bind_ok.mpr ⟨_, s, load8_ok.mpr ⟨a.active.symm, rfl⟩, pure_ok.mpr ⟨by decide, rfl⟩⟩

/-- An initialised account that is not frozen. -/
theorem init_goes {a : UInt64} {s : SvmState} (h : s.readU8 (a + 88 + Tok.state) = 1) : initialised a s = .ok true s := by
  unfold initialised
  exact bind_ok.mpr ⟨_, s, load8_ok.mpr ⟨h.symm, rfl⟩, pure_ok.mpr ⟨by decide, rfl⟩⟩

theorem tokens_goes {a mint owner : UInt64} {s : SvmState} (h : Usable s a (readPubkey s (mint + 8)) (readPubkey s owner)) :
    tokensOf a mint owner s = .ok true s := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold tokensOf
  refine bind_ok.mpr ⟨true, s, holds_go h1 h2 h3, ?_⟩
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine bind_ok.mpr ⟨true, s, init_goes h5, ?_⟩
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨(decide_eq_true h4).symm, rfl⟩

theorem quote_goes {a owner : UInt64} {s : SvmState} (h : Usable s a quoteMint (readPubkey s owner)) : quoteAccountOf a owner s = .ok true s := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold quoteAccountOf
  refine bind_ok.mpr ⟨true, s, is_ok.mpr ⟨(decide_eq_true h1).symm, rfl⟩, ?_⟩
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine bind_ok.mpr ⟨_, s, len_ok.mpr ⟨h2.symm, rfl⟩, ?_⟩
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  refine bind_ok.mpr ⟨true, s, is_ok.mpr ⟨(decide_eq_true h3).symm, rfl⟩, ?_⟩
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine bind_ok.mpr ⟨true, s, init_goes h5, ?_⟩
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨(decide_eq_true h4).symm, rfl⟩

theorem undelegated_goes {a : UInt64} {s : SvmState} (h1 : s.readU32 (a + 88 + Tok.delegate) = 0) (h2 : s.readU32 (a + 88 + Tok.closeAuthority) = 0) :
    undelegated a s = .ok true s := by
  unfold undelegated
  exact bind_ok.mpr ⟨_, s, load32_ok.mpr ⟨h1.symm, rfl⟩, bind_ok.mpr ⟨_, s, load32_ok.mpr ⟨h2.symm, rfl⟩, pure_ok.mpr ⟨by decide, rfl⟩⟩⟩

/-! ### What a holder of shares brings -/

/-- **A redemption that may be asked for.** The accounts are, in this order: the holder, the pool, its market, the pool's escrow for
    shares, the new request, the holder's share account, the holder's quote account, the share mint, the Token program, the System
    program. `data` is where the instruction's data stand: the shares at 1, the number of the request at 18. -/
structure Redeemable (s : SvmState) (arr data program : UInt64) (bump : UInt8) : Prop where
  signs : s.readU8 (role s arr 0 + 1) ≠ 0
  writes : ∀ j ∈ [(0 : UInt64), 1, 3, 4, 5], s.readU8 (role s arr j + 2) ≠ 0
  pool : IsPool s (role s arr 1) program
  place : PoolPlace s (role s arr 1) program
  market : nameOf s arr 2 = readPubkey s (role s arr 1 + 88 + Pool.market)
  escrow : nameOf s arr 3 = readPubkey s (role s arr 1 + 88 + Pool.shareEscrow)
  mint : nameOf s arr 7 = readPubkey s (role s arr 1 + 88 + Pool.shareMint)
  token : nameOf s arr 8 = tokenProgram
  system : nameOf s arr 9 = ⟨0, 0, 0, 0⟩
  some : s.readU64 (data + 1) ≠ 0
  active : MarketActive s (role s arr 2) (role s arr 1)
  shares : Usable s (role s arr 5) (nameOf s arr 7) (nameOf s arr 0)
  free : s.readU32 (role s arr 5 + 88 + Tok.delegate) = 0
  closes : s.readU32 (role s arr 5 + 88 + Tok.closeAuthority) = 0
  quote : Usable s (role s arr 6) quoteMint (nameOf s arr 0)
  clock : s.unixTimestamp < 0x8000000000000000
  canonical : Canonical s (role s arr 1) (role s arr 0) program (role s arr 4) (s.readU32 (data + 18)) bump
  unused : Unused s (role s arr 4)

section
variable {k : Nat} {s t : SvmState}

theorem MarketActive.uses {m p : UInt64} (h : MarketActive s m p) (u : Uses k s t) (n : Near s m ∧ Near s (m + 88)) (n' : Near s (p + 88)) : MarketActive t m p :=
  ⟨(u.name n.1 (by decide)).trans h.owner, (u.word n.1 (by decide)).trans h.size, (CancelGoes.half u n.1 (by decide)).trans h.magic,
    (u.name n.2 (by decide)).trans h.dex, by rw [u.word n.2 (by decide), u.word n' (by decide)]; exact h.id, (u.byte n.2 (by decide)).trans h.active⟩

theorem usable_uses {a : UInt64} {mint owner : Pubkey} (h : Usable s a mint owner) (u : Uses k s t) (n : Near s a ∧ Near s (a + 88)) : Usable t a mint owner := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨(u.name n.1 (by decide)).trans h1, (u.word n.1 (by decide)).trans h2, (u.name n.1 (by decide)).trans h3, (u.name n.2 (by decide)).trans h4,
    (u.byte n.2 (by decide)).trans h5⟩
end

/-- The checks of the accounts. `z` is the state after the pool's check. -/
theorem checks_go {s z : SvmState} {arr data program : UInt64} {bump : UInt8} (r : Redeemable s arr data program bump) (i : Input s arr 10)
    (d : Near s data) (u : Uses 184 s z) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) :
    checkRedeem arr data (role s arr 1 + 88) z = .ok () z := by
  have n (j : UInt64) (l : j.toNat < 10) : Near s (role s arr j) ∧ Near s (role s arr j + 88) := near (i.acc j l) top
  have at_ (j : UInt64) (l : j.toNat < 10) : acc arr j z = .ok (role s arr j) z := acc_ok.mpr ⟨(i.same u.ran j l).symm, rfl⟩
  have nm (j : UInt64) (l : j.toNat < 10) : readPubkey z (role s arr j + 8) = nameOf s arr j := u.name (n j l).1 (by decide)
  have pf (o : UInt64) (l : o.toNat ≤ 4096) : readPubkey z (role s arr 1 + 88 + o) = readPubkey s (role s arr 1 + 88 + o) := u.name (n 1 (by decide)).2 l
  unfold checkRedeem
  refine bind_ok.mpr ⟨_, z, at_ 2 (by decide), bind_ok.mpr ⟨role s arr 0 + 8, z, bind_ok.mpr ⟨_, z, at_ 0 (by decide), pure_ok.mpr ⟨rfl, rfl⟩⟩, ?_⟩⟩
  refine bind_ok.mpr ⟨(), z, key_ok.mpr ⟨(nm 2 (by decide)).trans (r.market.trans (pf _ (by decide)).symm), rfl⟩, bind_ok.mpr ⟨_, z, at_ 3 (by decide), ?_⟩⟩
  refine bind_ok.mpr ⟨(), z, key_ok.mpr ⟨(nm 3 (by decide)).trans (r.escrow.trans (pf _ (by decide)).symm), rfl⟩, bind_ok.mpr ⟨_, z, at_ 7 (by decide), ?_⟩⟩
  refine bind_ok.mpr ⟨(), z, key_ok.mpr ⟨(nm 7 (by decide)).trans (r.mint.trans (pf _ (by decide)).symm), rfl⟩, bind_ok.mpr ⟨_, z, at_ 8 (by decide), ?_⟩⟩
  refine bind_ok.mpr ⟨(), z, token_ok.mpr ⟨(nm 8 (by decide)).trans r.token, rfl⟩, bind_ok.mpr ⟨_, z, at_ 9 (by decide), ?_⟩⟩
  refine bind_ok.mpr ⟨(), z, ?_, bind_ok.mpr ⟨_, z, load64_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨(), z, require_ok.mpr ⟨?_, rfl⟩, ?_⟩⟩⟩
  · unfold requireSystem systemKey
    exact bind_ok.mpr ⟨true, z, is_ok.mpr ⟨(decide_eq_true ((nm 9 (by decide)).trans r.system)).symm, rfl⟩, require_ok.mpr ⟨rfl, rfl⟩⟩
  · rw [u.word d (by decide)]; exact bne_iff_ne.mpr r.some
  refine bind_ok.mpr ⟨0, z, active_goes (r.active.uses u (n 2 (by decide)) (n 1 (by decide)).2), bind_ok.mpr ⟨(), z, require_ok.mpr ⟨rfl, rfl⟩, ?_⟩⟩
  have us : Usable z (role s arr 5) (readPubkey z (role s arr 7 + 8)) (readPubkey z (role s arr 0 + 8)) := by
    rw [nm 7 (by decide), nm 0 (by decide)]; exact usable_uses r.shares u (n 5 (by decide))
  have uq : Usable z (role s arr 6) quoteMint (readPubkey z (role s arr 0 + 8)) := by
    rw [nm 0 (by decide)]; exact usable_uses r.quote u (n 6 (by decide))
  refine bind_ok.mpr ⟨_, z, at_ 5 (by decide), bind_ok.mpr ⟨_, z, at_ 7 (by decide), bind_ok.mpr ⟨true, z, tokens_goes us, ?_⟩⟩⟩
  refine bind_ok.mpr ⟨(), z, require_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨_, z, at_ 5 (by decide), bind_ok.mpr ⟨true, z, ?_, ?_⟩⟩⟩
  · exact undelegated_goes ((CancelGoes.half u (n 5 (by decide)).2 (by decide)).trans r.free) ((CancelGoes.half u (n 5 (by decide)).2 (by decide)).trans r.closes)
  refine bind_ok.mpr ⟨(), z, require_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨_, z, at_ 6 (by decide), bind_ok.mpr ⟨true, z, quote_goes uq, ?_⟩⟩⟩
  exact require_ok.mpr ⟨rfl, rfl⟩

theorem asker_goes {s : SvmState} {arr : UInt64} (signs : s.readU8 (role s arr 0 + 1) ≠ 0)
    (writes : ∀ j ∈ [(0 : UInt64), 1, 3, 4, 5], s.readU8 (role s arr j + 2) ≠ 0) : checkAsker arr s = .ok () s := by
  have at_ (j : UInt64) : acc arr j s = .ok (role s arr j) s := acc_ok.mpr ⟨rfl, rfl⟩
  have w (j : UInt64) (m : j ∈ [(0 : UInt64), 1, 3, 4, 5]) : Wrapper.requireWritable (role s arr j) s = .ok () s := writes_go (writes j m)
  unfold checkAsker
  exact bind_ok.mpr ⟨_, s, at_ 0, bind_ok.mpr ⟨(), s, signed_ok.mpr ⟨signs, rfl⟩, bind_ok.mpr ⟨_, s, at_ 0, bind_ok.mpr ⟨(), s, w 0 (by simp),
    bind_ok.mpr ⟨_, s, at_ 1, bind_ok.mpr ⟨(), s, w 1 (by simp), bind_ok.mpr ⟨_, s, at_ 3, bind_ok.mpr ⟨(), s, w 3 (by simp),
    bind_ok.mpr ⟨_, s, at_ 4, bind_ok.mpr ⟨(), s, w 4 (by simp), bind_ok.mpr ⟨_, s, at_ 5, w 5 (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-! ### The block -/

/-- What stands in the block: the accounts, what the instruction says, and the lamports for the new account. -/
def wants (s : SvmState) (arr data program o : UInt64) : UInt64 :=
  if o = Ask.fund then s.readU64 (data + 30) else asks s arr 9 6 5 program (redeemSays s data) o

theorem Note.of {f g : UInt64 → UInt64} {b : UInt64} {z : SvmState} {m : List UInt64} (h : Note f b z m) (e : ∀ o ∈ m, f o = g o) : Note g b z m :=
  ⟨h.low, h.high, fun o i => ⟨(h.words o i).1, (h.words o i).2.trans (e o i)⟩⟩

/-- The clock is written into the block. -/
theorem time_goes {b : UInt64} {z : SvmState} (room : 40 < z.stackSp.toNat) (top : z.stackSp.toNat ≤ ACC_MEM_LO.toNat) (aligned : z.stackSp.toNat % 8 = 0)
    (time : z.unixTimestamp < 0x8000000000000000) : ∃ t, askTime b z = .ok () t ∧ t.stackSp.toNat % 8 = 0 := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  obtain ⟨c, y, al⟩ : ∃ c y, stackAlloc 40 z = .ok c y := ⟨_, _, rfl⟩
  obtain ⟨e, sp, -⟩ := alloc_ok al (by decide) (Nat.le_of_lt room)
  have n40 : (40 : UInt64).toNat = 40 := rfl
  have same : y.unixTimestamp = z.unixTimestamp := (kept al).unix
  obtain ⟨t, run, -⟩ := clock_goes (c := c) (s := y) (by omega) (by omega) (by omega) (by rw [same]; exact time)
  have flat : t.stackSp = y.stackSp := by
    unfold readClock at run
    obtain ⟨_, _, c1, c2⟩ := bind_ok.mp run
    obtain ⟨_, _, c3, c4⟩ := bind_ok.mp c2
    obtain rfl := (reads c3).symm
    obtain rfl := (reads c4).symm
    exact (clock_wrote c1 (by omega)).sp
  refine ⟨(t.writeU64 (b + Ask.slot) (t.readU64 (c + 0))).writeU64 (b + Ask.time) ((t.writeU64 (b + Ask.slot) (t.readU64 (c + 0))).readU64 (c + 32)), ?_, ?_⟩
  · unfold askTime
    exact bind_ok.mpr ⟨c, y, al, bind_ok.mpr ⟨(), t, run, rfl⟩⟩
  · show t.stackSp.toNat % 8 = 0
    rw [flat, sp]; omega

/-- **`RequestRedeem` up to its first write to an account goes through**, and the block says what the request is made of. -/
theorem head_goes {s : SvmState} {arr data program : UInt64} {bump : UInt8} (r : Redeemable s arr data program bump) (i : Input s arr 10)
    (room : 4096 ≤ s.stackSp.toNat) (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (aligned : s.stackSp.toNat % 8 = 0) (d : Near s data)
    (ng : s.stackSp.toNat ≤ program.toNat ∧ program.toNat < 2 ^ 63) :
    ∃ b y, redeemHead arr data program s = .ok (role s arr 1 + 88, b) y ∧ Uses 592 s y ∧ Note (wants s arr data program) b y (Ask.fund :: noted) ∧
      y.readU64 (b + Ask.bump) = bump.toUInt64 ∧ y.stackSp.toNat % 8 = 0 ∧ Local s y ∧ b.toNat + 136 ≤ s.stackSp.toNat := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have top' : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have n (j : UInt64) (l : j.toNat < 10) : Near s (role s arr j) ∧ Near s (role s arr j + 88) := near (i.acc j l) top'
  have c1 := asker_goes r.signs r.writes
  obtain ⟨z, c2, us, al2⟩ := pool_goes r.pool (i.acc 1 (by decide)) (by omega) top aligned ⟨ng.1, by omega⟩ r.place
  have c3 := checks_go r i d us top'
  have q1 := us.room; have q2 := us.low
  obtain ⟨b, y0, al⟩ : ∃ b y, stackAlloc Ask.block z = .ok b y := ⟨_, _, rfl⟩
  have g0 := block_begun (f := asks s arr 9 6 5 program (redeemSays s data)) us (setting_ok c2) al (by omega) top'
  obtain ⟨e0, sp0, -⟩ := alloc_ok al (by decide) (show Ask.block.toNat ≤ _ by have : Ask.block.toNat = 136 := rfl; omega)
  have n136 : Ask.block.toNat = 136 := rfl
  have l0 : Local s y0 := (kept c2).trans (kept al)
  have r0 := g0.uses.room; have r0' := g0.uses.low
  -- the first words
  obtain ⟨y1, st, a1⟩ : ∃ t, startAsk b arr data program y0 = .ok () t ∧ t.stackSp.toNat % 8 = 0 := by
    obtain ⟨t, run, al⟩ := time_goes (b := b) (z := y0) (by omega) (by omega) (by rw [sp0]; omega) (by rw [l0.unix]; exact r.clock)
    unfold startAsk
    exact ⟨_, bind_ok.mpr ⟨(), t, run, rfl⟩, al⟩
  have g1 := started st i (by decide) g0 rfl rfl (by omega)
  obtain ⟨y2, nt, a2⟩ : ∃ t, redeemNotes arr data b y1 = .ok () t ∧ t.stackSp = y1.stackSp := ⟨_, rfl, rfl⟩
  have g2 := redeem_noted g1 i nt
  have r2 := g2.some.uses.room; have r2' := g2.some.uses.low
  have low := g2.some.note.low; have high := g2.some.note.high; have under := g2.some.top
  have full := (g2.all d).note
  -- the lamports for the new account
  have fund : y2.readU64 (b + Ask.fund) = s.readU64 (data + 30) := by
    have ob : (b + Ask.fund).toNat = b.toNat + 104 := plus (n := 104) (by simp; omega)
    have od : (data + 30).toNat = data.toNat + 30 := plus (n := 30) (by have := d.2; simp; omega)
    have dl := d.1; have dh := d.2
    have last : ∃ z : SvmState, y2 = z.writeU64 (b + Ask.fund) (z.readU64 (data + 30)) := by
      unfold redeemNotes at nt
      obtain ⟨_, _, -, nt⟩ := bind_ok.mp nt; obtain ⟨_, _, -, nt⟩ := bind_ok.mp nt
      obtain ⟨_, _, -, nt⟩ := bind_ok.mp nt; obtain ⟨_, _, -, nt⟩ := bind_ok.mp nt
      obtain ⟨_, _, -, nt⟩ := bind_ok.mp nt; obtain ⟨_, _, -, nt⟩ := bind_ok.mp nt
      obtain ⟨_, _, -, nt⟩ := bind_ok.mp nt; obtain ⟨_, _, -, nt⟩ := bind_ok.mp nt
      obtain ⟨_, _, -, nt⟩ := bind_ok.mp nt; obtain ⟨_, _, -, nt⟩ := bind_ok.mp nt
      obtain ⟨_, _, -, nt⟩ := bind_ok.mp nt; obtain ⟨_, _, -, nt⟩ := bind_ok.mp nt
      obtain ⟨_, _, -, nt⟩ := bind_ok.mp nt
      obtain ⟨_, z, l, nt⟩ := bind_ok.mp nt
      obtain ⟨rfl, rfl⟩ := load64_ok.mp l
      exact ⟨_, store64_ok.mp nt⟩
    obtain ⟨z, ez⟩ := last
    have w : Wrote (b + Ask.fund).toNat 8 z y2 := by rw [ez]; exact wrote64 z (by omega)
    have v : y2.readU64 (b + Ask.fund) = z.readU64 (data + 30) := by rw [ez]; exact SvmState.readU64_writeU64_same ..
    exact (v.trans (w.r64 (.inr (by omega)) (by omega)).symm).trans (g2.some.uses.word d (by decide))
  have note2 : Note (wants s arr data program) b y2 (Ask.fund :: noted) := by
    have h := Note.of (g := wants s arr data program) full fun o m => by
      have ne : o ≠ Ask.fund := by
        rintro rfl; revert m; decide
      exact (ite_eq_right ne).symm
    refine ⟨h.low, h.high, fun o m => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨by decide, fund⟩
    · exact h.words o m
  have l2 : Local s y2 := (l0.trans (kept st)).trans (kept nt)
  have nm (j : UInt64) (l : j.toNat < 10) : readPubkey y2 (role s arr j + 8) = nameOf s arr j := g2.some.uses.name (n j l).1 (by decide)
  obtain ⟨y3, c4, bumped, a3⟩ := new_goes (f := wants s arr data program) (bump := bump) note2 (fun o m => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl | rfl <;> decide) (i.acc 4 (by decide)) (i.acc 1 (by decide))
    (i.acc 0 (by decide)) (show Near y2 program from ⟨by omega, ng.2⟩) (by
      have h := r.canonical
      unfold Canonical at h ⊢
      have g : readPubkey y2 program = readPubkey s program := g2.some.uses.key (by omega) (by omega)
      show ConstructiveTokenOpsAuto.CanonicalBump (MarketUse.seeds requestTag (readPubkey y2 (role s arr 1 + 8)) (pubkeyToBytes (readPubkey y2 (role s arr 0 + 8)) ++
        u32ToLeBytes (s.readU32 (data + 18)).toUInt64.toUInt32)) (pubkeyToBytes (readPubkey y2 program)) (pubkeyToBytes (readPubkey y2 (role s arr 4 + 8))) bump
      rw [nm 1 (by decide), nm 0 (by decide), nm 4 (by decide), g, UInt32.toUInt32_toUInt64]
      exact h) (by
      have m := (n 4 (by decide)).1
      exact ⟨(g2.some.uses.word m (by decide)).trans r.unused.1, (g2.some.uses.name m (by decide)).trans r.unused.2⟩)
    (by omega) (by omega) (by rw [a2]; exact a1)
  obtain ⟨g3, -⟩ := request_free c4 (Fill.mk g2.some.uses g2.some.setting note2 under) (by simp) (by decide) (n 4 (by decide)).1 (by omega)
  refine ⟨b, y3, ?_, g3.uses, g3.note, bumped, a3, l2.trans (kept c4), under⟩
  exact bind_ok.mpr ⟨_, _, c1, bind_ok.mpr ⟨_, _, acc_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨_, _, c2, bind_ok.mpr ⟨_, _, c3, bind_ok.mpr ⟨_, _, al,
    bind_ok.mpr ⟨_, _, st, bind_ok.mpr ⟨_, _, nt, bind_ok.mpr ⟨_, _, c4, rfl⟩⟩⟩⟩⟩⟩⟩⟩

/-- The head and the rest make up the instruction. -/
theorem redeem_joined (arr data program : UInt64) :
    requestRedeem arr data program = redeemHead arr data program >>= fun x => redeemEnd arr data x.1 x.2 := by
  rw [redeem_split]
  unfold redeemHead
  simp only [bind_assoc, pure_bind]

end PerpUpG0004.RedeemChecks
