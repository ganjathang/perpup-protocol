/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What an accepted `AssertGraduationV1` says about the accounts that a pool begins with, in terms of the chain alone.
-/
import PerpUpG0004.LoaderGraduated
import PerpUpG0004.VerifierAccounts

set_option autoImplicit false

namespace PerpUpG0004.Loader.Verifier

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004.Loader PerpUpG0004.Verifier
open PerpUpG0004.VerifierReads PerpUpG0004.VerifierAccounts
open PerpUpG0004.LpSteps (tokenProgram)

variable {x : Instr}

/-- The data of account `i`, and `n` words of them from `o` on that are zero. -/
abbrev _root_.PerpUpG0004.Loader.Instr.held (x : Instr) (i : Nat) : ByteArray := (x.account i).data
def Blank (d : ByteArray) (o n : Nat) : Prop := ∀ j < n, byteArrayReadU64 d (o + 8 * j) = 0

/-- The account at `a` is seen in the state `e` as the chain stores it under the key of position `i`. -/
structure Seen (x : Instr) (e : SvmState) (a : UInt64) (i : Nat) : Prop where
  key : readPubkey e (a + 8) = x.key i
  owner : readPubkey e (a + 40) = (x.account i).owner
  bytes : ∀ o < (x.held i).size, e.mem (a + 88 + UInt64.ofNat o) = byteArrayRead (x.held i) o

section
variable {s e : SvmState} {a : UInt64} {i n : Nat}

/-- An account above the stack is seen as before. -/
theorem seen_later (h : Shows x s a i) (w : Went n s e) (low : s.stackSp.toNat ≤ a.toNat) (high : a.toNat < 2 ^ 62)
    (small : (x.held i).size ≤ 4096) : Seen x e a i := by
  have p (o : UInt64) (l : o.toNat ≤ 5000) : (a + o).toNat = a.toNat + o.toNat := plus (by omega)
  have p8 : (a + 8).toNat = a.toNat + 8 := p 8 (by decide)
  have p40 : (a + 40).toNat = a.toNat + 40 := p 40 (by decide)
  have p88 : (a + 88).toNat = a.toNat + 88 := p 88 (by decide)
  refine ⟨(w.key (by omega) (by omega)).trans h.key, (w.key (by omega) (by omega)).trans h.owner, fun o l => ?_⟩
  have l : o < (x.account i).data.size := l
  have small : (x.account i).data.size ≤ 4096 := small
  have q : (UInt64.ofNat o).toNat = o := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  exact (w.mem _ (by rw [plus (by omega), p88, q]; omega)).trans (h.bytes o l)

theorem size_later (h : Shows x s a i) (w : Went n s e) (low : s.stackSp.toNat ≤ a.toNat) (high : a.toNat < 2 ^ 62) {z : UInt64}
    (sized : e.readU64 (a + 80) = z) : (x.held i).size = z.toNat := by
  have p80 : (a + 80).toNat = a.toNat + 80 := plus (show a.toNat + 80 < _ by omega)
  rw [← sized, w.r64 (by omega) (by omega)]
  exact h.size.symm

theorem Seen.word (h : Seen x e a i) {o : UInt64} (l : o.toNat + 8 ≤ (x.held i).size) :
    e.readU64 (a + 88 + o) = byteArrayReadU64 (x.held i) o.toNat := MemBytes.readU64_byteArray_at_of_mem l h.bytes
theorem Seen.half (h : Seen x e a i) {o : UInt64} (l : o.toNat + 4 ≤ (x.held i).size) :
    e.readU32 (a + 88 + o) = byteArrayReadU32 (x.held i) o.toNat := MemBytes.readU32_byteArray_at_of_mem l h.bytes
theorem Seen.name (h : Seen x e a i) {o : UInt64} (l : o.toNat + 32 ≤ (x.held i).size) :
    readPubkey e (a + 88 + o) = byteArrayReadPubkey (x.held i) o.toNat := MemBytes.readPubkey_byteArray_at_of_mem l h.bytes
theorem Seen.first (h : Seen x e a i) (l : 32 ≤ (x.held i).size) : readPubkey e (a + 88) = byteArrayReadPubkey (x.held i) 0 := by
  have := h.name (o := 0) (by simpa using l)
  rwa [UInt64.add_zero] at this
theorem Seen.byte (h : Seen x e a i) {o : UInt64} (l : o.toNat < (x.held i).size) :
    e.readU8 (a + 88 + o) = byteArrayRead (x.held i) o.toNat := by
  have := h.bytes o.toNat l
  rwa [UInt64.ofNat_toNat] at this
theorem Seen.blank (h : Seen x e a i) {o k : UInt64} (z : Zeros e (a + 88 + o) k) (l : o.toNat + 8 * k.toNat ≤ (x.held i).size)
    (small : (x.held i).size ≤ 4096) : Blank (x.held i) o.toNat k.toNat := by
  intro j lj
  have q : (UInt64.ofNat j).toNat = j := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have m : (8 * UInt64.ofNat j).toNat = 8 * j := by rw [UInt64.toNat_mul, q]; show 8 * j % 2 ^ 64 = _; omega
  have p : (o + 8 * UInt64.ofNat j).toNat = o.toNat + 8 * j := by rw [plus (by omega), m]
  have r := z (UInt64.ofNat j) (by omega)
  rw [UInt64.add_assoc, h.word (by omega), p] at r
  exact r
end

/-- An escrow of the pool, as the chain stores account `i`: an empty account of the Token program for this mint that the pool,
    account 2, alone may move or close. -/
structure EmptyEscrow (x : Instr) (i : Nat) (mint : Pubkey) : Prop where
  owned : (x.account i).owner = ⟨TOKEN_PROGRAM_0, TOKEN_PROGRAM_1, TOKEN_PROGRAM_2, TOKEN_PROGRAM_3⟩
  size : (x.held i).size = 165
  mint : byteArrayReadPubkey (x.held i) 0 = mint
  authority : byteArrayReadPubkey (x.held i) 32 = x.key 2
  empty : byteArrayReadU64 (x.held i) 64 = 0
  open_ : byteArrayRead (x.held i) 108 = 1
  delegate : Blank (x.held i) 72 4 ∧ byteArrayReadU64 (x.held i) 121 = 0
  native : byteArrayReadU64 (x.held i) 109 = 0
  close : Blank (x.held i) 129 4

/-- The accounts that a pool begins with, as the chain stores them: 0 release, 1 price account, 2 pool, 3 DEX, 5 market,
    6 portfolio, 7 matcher account, 8 price adapter's account, 9 to 12 escrows. -/
structure Begun (x : Instr) : Prop where
  /-- Every program is the one that the release names. -/
  programs : (x.account 1).owner = byteArrayReadPubkey (x.held 0) Rel.feedProgram.toNat ∧
    (x.account 5).owner = byteArrayReadPubkey (x.held 0) Rel.core.toNat ∧
    (x.account 6).owner = byteArrayReadPubkey (x.held 0) Rel.core.toNat ∧
    (x.account 7).owner = byteArrayReadPubkey (x.held 0) Rel.matcher.toNat ∧
    (x.account 8).owner = byteArrayReadPubkey (x.held 0) Rel.adapter.toNat
  /-- One price, that of the price account, stands in the market and in the adapter's account, taken in the same slot. -/
  price : byteArrayReadU64 (x.held 5) Mkt.markPrice.toNat = byteArrayReadU64 (x.held 1) Price.price.toNat ∧
    byteArrayReadU64 (x.held 8) Adp.basePrice.toNat = byteArrayReadU64 (x.held 1) Price.price.toNat ∧
    byteArrayReadU64 (x.held 8) Adp.movedAt.toNat = byteArrayReadU64 (x.held 5) Mkt.lastOracleSlot.toNat
  /-- That price is one of this coin, settled, within the policy's bounds and with a narrow confidence interval. -/
  coin : byteArrayReadPubkey (x.held 1) Price.feedId.toNat = byteArrayReadPubkey x.data Dat.mint.toNat ∧
    byteArrayReadU64 (x.held 1) Price.settled.toNat = 1 ∧ Policy.PRICE_MIN ≤ byteArrayReadU64 (x.held 1) Price.price.toNat ∧
    byteArrayReadU64 (x.held 1) Price.price.toNat ≤ Policy.PRICE_MAX ∧
    byteArrayReadU64 (x.held 1) Price.conf.toNat * Policy.BPS ≤ byteArrayReadU64 (x.held 1) Price.price.toNat * Policy.MAX_CONF_BPS
  /-- The market is one of the DEX, and only the pool may add to its buffer; it has no insurance authority. -/
  market : byteArrayReadPubkey (x.held 5) Mkt.dex.toNat = x.key 3 ∧ byteArrayReadPubkey (x.held 5) Mkt.bufferAuth.toNat = x.key 2 ∧
    Blank (x.held 5) Mkt.insuranceAuth.toNat 4
  /-- Nobody holds a position in it, nothing is owed, and it has no history. -/
  untouched : Blank (x.held 5) Mkt.exposure.toNat 6 ∧ Blank (x.held 5) Mkt.claims.toNat 2 ∧ Blank (x.held 5) Mkt.history.toNat 6
  /-- The portfolio is the pool's, with this matcher, all its capital free and no position. -/
  portfolio : byteArrayReadPubkey (x.held 6) Pfl.dex.toNat = x.key 3 ∧ byteArrayReadPubkey (x.held 6) Pfl.owner.toNat = x.key 2 ∧
    byteArrayReadPubkey (x.held 6) Pfl.matcher.toNat = x.key 7 ∧
    byteArrayReadU64 (x.held 6) Pfl.capital.toNat = byteArrayReadU64 x.data Dat.capital.toNat ∧
    Blank (x.held 6) Pfl.totals.toNat 3 ∧ Blank (x.held 6) Pfl.legs.toNat 96
  /-- The matcher account serves this portfolio in this market at the price of this adapter, with the terms of the policy. -/
  matcher : byteArrayReadPubkey (x.held 7) Mtx.adapter.toNat = x.key 8 ∧ byteArrayReadPubkey (x.held 7) Mtx.portfolio.toNat = x.key 6 ∧
    byteArrayReadU64 (x.held 7) Mtx.marketId.toNat = byteArrayReadU64 (x.held 5) Mkt.marketId.toNat ∧
    byteArrayReadU64 (x.held 7) Mtx.halfSpread.toNat = Matcher.Policy.HALF_SPREAD_BPS ∧
    byteArrayReadU64 (x.held 7) Mtx.skew.toNat = Matcher.Policy.SKEW_BPS ∧
    byteArrayReadU64 (x.held 7) Mtx.slope.toNat = Matcher.Policy.ABOVE_CAPACITY_SLOPE_BPS
  /-- The adapter's account reads this price account of the feed program for this coin, and serves this market of this Core. -/
  adapter : byteArrayReadPubkey (x.held 8) Adp.core.toNat = byteArrayReadPubkey (x.held 0) Rel.core.toNat ∧
    byteArrayReadPubkey (x.held 8) Adp.market.toNat = x.key 5 ∧ byteArrayReadPubkey (x.held 8) Adp.feed.toNat = x.key 1 ∧
    byteArrayReadPubkey (x.held 8) Adp.feedOwner.toNat = byteArrayReadPubkey (x.held 0) Rel.feedProgram.toNat ∧
    byteArrayReadPubkey (x.held 8) Adp.feedId.toNat = byteArrayReadPubkey x.data Dat.mint.toNat ∧
    byteArrayReadPubkey (x.held 8) Adp.dex.toNat = x.key 3 ∧
    byteArrayReadU64 (x.held 8) Adp.marketId.toNat = byteArrayReadU64 (x.held 5) Mkt.marketId.toNat
  /-- The escrows of deposits, shares, released money and fees. -/
  escrows : EmptyEscrow x 9 (byteArrayReadPubkey (x.held 0) Rel.quoteMint.toNat) ∧
    EmptyEscrow x 10 (byteArrayReadPubkey x.data Dat.shareMint.toNat) ∧
    EmptyEscrow x 11 (byteArrayReadPubkey (x.held 0) Rel.quoteMint.toNat) ∧
    EmptyEscrow x 12 (byteArrayReadPubkey (x.held 0) Rel.quoteMint.toNat)
  /-- There is capital, and at most one quote atom for each share atom. -/
  supply : byteArrayReadU64 x.data Dat.capital.toNat ≠ 0 ∧
    byteArrayReadU64 x.data Dat.capital.toNat ≤ byteArrayReadU64 x.data Dat.supply.toNat

theorem escrow_seen {e : SvmState} {a mint authority : UInt64} {i : Nat} {m : Pubkey} (h : EscrowStarts e a mint authority)
    (v : Seen x e a i) (size : (x.held i).size = 165) (em : readPubkey e mint = m) (ea : readPubkey e authority = x.key 2) :
    EmptyEscrow x i m where
  owned := v.owner.symm.trans h.owned
  size := size
  mint := (v.first (by omega)).symm.trans (h.mint.trans em)
  authority := (v.name (o := Tok.owner) (by rw [size]; decide)).symm.trans (h.authority.trans ea)
  empty := (v.word (o := Tok.amount) (by rw [size]; decide)).symm.trans h.empty
  open_ := (v.byte (o := Tok.state) (by rw [size]; decide)).symm.trans h.open_
  delegate := ⟨v.blank (o := Tok.delegate) h.delegate (by rw [size]; decide) (by omega),
    (v.word (o := Tok.delegatedAmount) (by rw [size]; decide)).symm.trans h.delegated⟩
  native := (v.word (o := Tok.native) (by rw [size]; decide)).symm.trans h.native
  close := v.blank (o := Tok.close) h.close (by rw [size]; decide) (by omega)

/-- **What a pool begins with.** If the Verifier accepts an instruction whose data begin with the byte 0, the accounts that the
    chain stores under the keys of the instruction are `Begun`. Nothing is assumed about them. -/
theorem begun_on_chain (b : x.Small) {u : Unit} {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok u t)
    (op : byteArrayRead x.data 0 = 0) : Begun x := by
  rcases from_loader b with r | r
  · exact absurd h (r u t)
  generalize entrypoint ACC_MEM_LO x.state = run at h r
  cases r with
  | release o _ _ => rw [op] at o; exact absurd o (by decide)
  | resolved o _ => rw [op] at o; exact absurd o (by decide)
  | emptied o _ => rw [op] at o; exact absurd o (by decide)
  | @graduation s arr _ g =>
    have deep := g.handed.deep; have low := g.handed.low; have high := g.handed.high
    have top : TOP = 0x300000000 := rfl
    have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
    obtain ⟨sa, sb, sc, sd, C⟩ := graduation_checks h (by omega) (by omega)
    obtain ⟨wa, -, -, wd⟩ := C.before
    have listed {y : SvmState} (w : Went 3000 s y) (i : UInt64) (l : i.toNat < 13) : y.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i) := by
      have e : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; show 8 * i.toNat % 2 ^ 64 = _; omega
      have p : (arr + 8 * i).toNat = arr.toNat + 8 * i.toNat := by rw [plus (by omega), e]
      exact w.r64 (by omega) (by omega)
    have place (i : UInt64) (l : i.toNat < 13) : s.stackSp.toNat ≤ (s.readU64 (arr + 8 * i)).toNat ∧ (s.readU64 (arr + 8 * i)).toNat < 2 ^ 62 := by
      have acc := (g.handed.input b).acc i l
      exact ⟨by have := acc.1; omega, by have := acc.2; omega⟩
    have sized {y : SvmState} (w : Went 3000 s y) (i : UInt64) (l : i.toNat < 13) {z : UInt64} (e : y.readU64 (s.readU64 (arr + 8 * i) + 80) = z) :
        (x.held i.toNat).size = z.toNat := size_later (g.handed.shows b i l) w (place i l).1 (place i l).2 e
    have seen {y : SvmState} (w : Went 3000 s y) (i : UInt64) (l : i.toNat < 13) (z : (x.held i.toNat).size ≤ 4096) :
        Seen x y (s.readU64 (arr + 8 * i)) i.toNat := seen_later (g.handed.shows b i l) w (place i l).1 (place i l).2 z
    have named {y : SvmState} (w : Went 3000 s y) (i : UInt64) (l : i.toNat < 13) : readPubkey y (s.readU64 (arr + 8 * i) + 8) = x.key i.toNat := by
      have e : (s.readU64 (arr + 8 * i) + 8).toNat = (s.readU64 (arr + 8 * i)).toNat + 8 := plus (by have := (place i l).2; simp; omega)
      rw [w.key (by have := (place i l).1; omega) (by have := (place i l).2; omega)]
      exact (g.handed.shows b i l).key
    have d := data_place b
    have whole : Dat.size.toNat = 281 := rfl
    have z := g.size
    have datum {y : SvmState} (w : Went 3000 s y) (o : UInt64) (l : o.toNat + 8 ≤ 281) : y.readU64 (x.dataAt + o) = byteArrayReadU64 x.data o.toNat := by
      have e : (x.dataAt + o).toNat = x.dataAt.toNat + o.toNat := plus (by omega)
      rw [w.r64 (by omega) (by omega), g.handed.keeps.data_word b (by omega)]
    have datum_key {y : SvmState} (w : Went 3000 s y) (o : UInt64) (l : o.toNat + 32 ≤ 281) :
        readPubkey y (x.dataAt + o) = byteArrayReadPubkey x.data o.toNat := by
      have e : (x.dataAt + o).toNat = x.dataAt.toNat + o.toNat := plus (by omega)
      rw [w.key (by omega) (by omega), g.handed.keeps.data_key b (by omega)]
    -- the release
    obtain ⟨r, rel⟩ := C.release
    obtain ⟨-, -, -, z0, -⟩ := EmptiedProofs.release_read rel
    rw [listed wa 0 (by decide)] at z0
    have z0 : (x.held 0).size = 544 := sized wa 0 (by decide) z0
    -- the price account
    obtain ⟨clock, out, v, e1, f1, w1, h1⟩ := C.source
    obtain ⟨-, record, able, settled, -⟩ := evidence_starts h1
    rw [listed wa 0 (by decide), listed w1 1 (by decide)] at record
    rw [listed w1 1 (by decide)] at able settled
    have z1 : (x.held 1).size = 304 := sized w1 1 (by decide) record.sized
    have r1 := seen w1 0 (by decide) (show (x.held 0).size ≤ 4096 by omega)
    have p1 := seen w1 1 (by decide) (show (x.held 1).size ≤ 4096 by omega)
    -- the market
    obtain ⟨e2, w2, form⟩ := C.form
    have form := form_ok form
    rw [listed wa 0 (by decide), listed w2 5 (by decide)] at form
    have z5 : (x.held 5).size = 456 := sized w2 5 (by decide) form.sized
    have r2 := seen w2 0 (by decide) (show (x.held 0).size ≤ 4096 by omega)
    have m2 := seen w2 5 (by decide) (show (x.held 5).size ≤ 4096 by omega)
    -- market, portfolio, matcher and adapter
    obtain ⟨found, values, q, e, w, h3, h4⟩ := C.sides
    have side := side_starts h3
    have oracle := oracle_starts h4
    simp only [listed wa 0 (by decide), listed w 1 (by decide), listed w 2 (by decide), listed w 3 (by decide), listed w 5 (by decide)]
      at side oracle
    obtain ⟨first, dex, insurer, buffer, portfolio, matcher⟩ := side
    obtain ⟨bound, starts⟩ := oracle
    have pf := portfolio.form; have mf := matcher.form; have af := bound.form
    rw [listed w 6 (by decide)] at pf
    rw [listed w 7 (by decide)] at mf
    rw [listed w 8 (by decide)] at af
    have z6 : (x.held 6).size = 904 := sized w 6 (by decide) pf.sized
    have z7 : (x.held 7).size = 232 := sized w 7 (by decide) mf.sized
    have z8 : (x.held 8).size = 464 := sized w 8 (by decide) af.sized
    have s0 := seen w 0 (by decide) (show (x.held 0).size ≤ 4096 by omega)
    have s1 := seen w 1 (by decide) (show (x.held 1).size ≤ 4096 by omega)
    have s5 := seen w 5 (by decide) (show (x.held 5).size ≤ 4096 by omega)
    have s6 := seen w 6 (by decide) (show (x.held 6).size ≤ 4096 by omega)
    have s7 := seen w 7 (by decide) (show (x.held 7).size ≤ 4096 by omega)
    have s8 := seen w 8 (by decide) (show (x.held 8).size ≤ 4096 by omega)
    obtain ⟨-, pdex, powner, pmatcher, pcapital, pfree, pempty⟩ := portfolio
    obtain ⟨-, -, -, madapter, -, mportfolio, mmarket, mspread, mskew, mslope⟩ := matcher
    obtain ⟨-, -, acore, amarket, afeed, afeedOwner, acoin, adex, aid⟩ := bound
    obtain ⟨-, -, -, -, -, -, moved, -, aprice, -, -⟩ := starts
    simp only [listed w 2 (by decide), listed w 3 (by decide), listed w 6 (by decide), listed w 7 (by decide)]
      at pdex powner pmatcher pcapital pfree pempty
    simp only [listed w 6 (by decide), listed w 7 (by decide), listed w 8 (by decide)]
      at madapter mportfolio mmarket mspread mskew mslope
    simp only [listed w 1 (by decide), listed w 3 (by decide), listed w 5 (by decide), listed w 8 (by decide)]
      at acore amarket afeed afeedOwner acoin adex aid moved aprice
    -- the escrows
    have four := escrows_start C.escrows
    simp only [listed wa 0 (by decide), listed wd 2 (by decide), listed wd 9 (by decide), listed wd 10 (by decide), listed wd 11 (by decide),
      listed wd 12 (by decide)] at four
    obtain ⟨n9, n10, n11, n12⟩ := four
    have z9 : (x.held 9).size = 165 := sized wd 9 (by decide) n9.sized
    have z10 : (x.held 10).size = 165 := sized wd 10 (by decide) n10.sized
    have z11 : (x.held 11).size = 165 := sized wd 11 (by decide) n11.sized
    have z12 : (x.held 12).size = 165 := sized wd 12 (by decide) n12.sized
    have rd := seen wd 0 (by decide) (show (x.held 0).size ≤ 4096 by omega)
    have quote := rd.name (o := Rel.quoteMint) (by show 160 + 32 ≤ (x.held 0).size; omega)
    have pool := named wd 2 (by decide)
    have more := supply_covers C.supply
    rw [datum wd Dat.capital (by decide), datum wd Dat.supply (by decide)] at more
    have price := s1.word (o := Price.price) (by show 73 + 8 ≤ (x.held 1).size; omega)
    have number := s5.word (o := Mkt.marketId) (by show 8 + 8 ≤ (x.held 5).size; omega)
    have p73 := p1.word (o := Price.price) (by show 73 + 8 ≤ (x.held 1).size; omega)
    have p81 := p1.word (o := Price.conf) (by show 81 + 8 ≤ (x.held 1).size; omega)
    have able1 := able.floor; have able2 := able.top; have able4 := able.narrow
    rw [p73] at able1 able2
    rw [p73, p81] at able4
    exact {
      programs := ⟨p1.owner.symm.trans (record.owned.trans (r1.name (o := Rel.feedProgram) (by show 128 + 32 ≤ (x.held 0).size; omega))),
        m2.owner.symm.trans (form.owned.trans (r2.name (o := Rel.core) (by show 288 + 32 ≤ (x.held 0).size; omega))),
        s6.owner.symm.trans (pf.owned.trans (s0.name (o := Rel.core) (by show 288 + 32 ≤ (x.held 0).size; omega))),
        s7.owner.symm.trans (mf.owned.trans (s0.name (o := Rel.matcher) (by show 352 + 32 ≤ (x.held 0).size; omega))),
        s8.owner.symm.trans (af.owned.trans (s0.name (o := Rel.adapter) (by show 320 + 32 ≤ (x.held 0).size; omega)))⟩
      price := ⟨(s5.word (o := Mkt.markPrice) (by show 280 + 8 ≤ (x.held 5).size; omega)).symm.trans (first.mark.trans price),
        (s8.word (o := Adp.basePrice) (by show 336 + 8 ≤ (x.held 8).size; omega)).symm.trans (aprice.trans price),
        (s8.word (o := Adp.movedAt) (by show 304 + 8 ≤ (x.held 8).size; omega)).symm.trans
          (moved.trans (first.slot.symm.trans (s5.word (o := Mkt.lastOracleSlot) (by show 288 + 8 ≤ (x.held 5).size; omega))))⟩
      coin := ⟨(p1.name (o := Price.feedId) (by show 41 + 32 ≤ (x.held 1).size; omega)).symm.trans
          (record.coin.trans (datum_key w1 Dat.mint (by decide))),
        (p1.word (o := Price.settled) (by show 296 + 8 ≤ (x.held 1).size; omega)).symm.trans settled, able1, able2, able4⟩
      market := ⟨(s5.name (o := Mkt.dex) (by show 16 + 32 ≤ (x.held 5).size; omega)).symm.trans (dex.trans (named w 3 (by decide))),
        (s5.name (o := Mkt.bufferAuth) (by show 144 + 32 ≤ (x.held 5).size; omega)).symm.trans (buffer.trans (named w 2 (by decide))),
        s5.blank (o := Mkt.insuranceAuth) insurer (by show 112 + 8 * 4 ≤ (x.held 5).size; omega) (show (x.held 5).size ≤ 4096 by omega)⟩
      untouched := ⟨s5.blank (o := Mkt.exposure) first.exposure (by show 320 + 8 * 6 ≤ (x.held 5).size; omega) (show (x.held 5).size ≤ 4096 by omega),
        s5.blank (o := Mkt.claims) first.claims (by show 376 + 8 * 2 ≤ (x.held 5).size; omega) (show (x.held 5).size ≤ 4096 by omega),
        s5.blank (o := Mkt.history) first.history (by show 400 + 8 * 6 ≤ (x.held 5).size; omega) (show (x.held 5).size ≤ 4096 by omega)⟩
      portfolio := ⟨(s6.name (o := Pfl.dex) (by show 8 + 32 ≤ (x.held 6).size; omega)).symm.trans (pdex.trans (named w 3 (by decide))),
        (s6.name (o := Pfl.owner) (by show 40 + 32 ≤ (x.held 6).size; omega)).symm.trans (powner.trans (named w 2 (by decide))),
        (s6.name (o := Pfl.matcher) (by show 72 + 32 ≤ (x.held 6).size; omega)).symm.trans (pmatcher.trans (named w 7 (by decide))),
        (s6.word (o := Pfl.capital) (by show 104 + 8 ≤ (x.held 6).size; omega)).symm.trans (pcapital.trans (datum w Dat.capital (by decide))),
        s6.blank (o := Pfl.totals) pfree (by show 112 + 8 * 3 ≤ (x.held 6).size; omega) (show (x.held 6).size ≤ 4096 by omega),
        s6.blank (o := Pfl.legs) pempty (by show 136 + 8 * 96 ≤ (x.held 6).size; omega) (show (x.held 6).size ≤ 4096 by omega)⟩
      matcher := ⟨(s7.name (o := Mtx.adapter) (by show 56 + 32 ≤ (x.held 7).size; omega)).symm.trans (madapter.trans (named w 8 (by decide))),
        (s7.name (o := Mtx.portfolio) (by show 144 + 32 ≤ (x.held 7).size; omega)).symm.trans (mportfolio.trans (named w 6 (by decide))),
        (s7.word (o := Mtx.marketId) (by show 176 + 8 ≤ (x.held 7).size; omega)).symm.trans (mmarket.trans number),
        (s7.word (o := Mtx.halfSpread) (by show 192 + 8 ≤ (x.held 7).size; omega)).symm.trans mspread,
        (s7.word (o := Mtx.skew) (by show 200 + 8 ≤ (x.held 7).size; omega)).symm.trans mskew,
        (s7.word (o := Mtx.slope) (by show 208 + 8 ≤ (x.held 7).size; omega)).symm.trans mslope⟩
      adapter := ⟨(s8.name (o := Adp.core) (by show 8 + 32 ≤ (x.held 8).size; omega)).symm.trans
          (acore.trans (s0.name (o := Rel.core) (by show 288 + 32 ≤ (x.held 0).size; omega))),
        (s8.name (o := Adp.market) (by show 40 + 32 ≤ (x.held 8).size; omega)).symm.trans (amarket.trans (named w 5 (by decide))),
        (s8.name (o := Adp.feed) (by show 72 + 32 ≤ (x.held 8).size; omega)).symm.trans (afeed.trans (named w 1 (by decide))),
        (s8.name (o := Adp.feedOwner) (by show 120 + 32 ≤ (x.held 8).size; omega)).symm.trans
          (afeedOwner.trans (s0.name (o := Rel.feedProgram) (by show 128 + 32 ≤ (x.held 0).size; omega))),
        (s8.name (o := Adp.feedId) (by show 152 + 32 ≤ (x.held 8).size; omega)).symm.trans (acoin.trans (datum_key w Dat.mint (by decide))),
        (s8.name (o := Adp.dex) (by show 424 + 32 ≤ (x.held 8).size; omega)).symm.trans (adex.trans (named w 3 (by decide))),
        (s8.word (o := Adp.marketId) (by show 456 + 8 ≤ (x.held 8).size; omega)).symm.trans (aid.trans number)⟩
      escrows := ⟨escrow_seen n9 (seen wd 9 (by decide) (show (x.held 9).size ≤ 4096 by omega)) z9 quote pool,
        escrow_seen n10 (seen wd 10 (by decide) (show (x.held 10).size ≤ 4096 by omega)) z10 (datum_key wd Dat.shareMint (by decide)) pool,
        escrow_seen n11 (seen wd 11 (by decide) (show (x.held 11).size ≤ 4096 by omega)) z11 quote pool,
        escrow_seen n12 (seen wd 12 (by decide) (show (x.held 12).size ≤ 4096 by omega)) z12 quote pool⟩
      supply := more }

end PerpUpG0004.Loader.Verifier
