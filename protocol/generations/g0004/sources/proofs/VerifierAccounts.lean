/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The state in which a pool begins, account by account: what each check of the Verifier's graduation accepts. A check here only
  reads, so every statement is about the state in which it ran.
-/
import PerpUpG0004.VerifierReads

set_option autoImplicit false

namespace PerpUpG0004.VerifierAccounts

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004.Verifier PerpUpG0004.VerifierReads
open PerpUpG0004.LpSteps (tokenProgram)

/-- A step that only reads leaves the state for the next one. -/
theorem step {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {b : β} {s t : SvmState} [i : Reads m] (h : (m >>= f) s = .ok b t) :
    ∃ a, m s = .ok a s ∧ f a s = .ok b t := by
  obtain ⟨a, u, h1, h2⟩ := bind_ok.mp h
  have e := i.same _ _ _ h1
  rw [e] at h1 h2
  exact ⟨a, h1, h2⟩

theorem byte_is {p o e : UInt64} {x k : UInt8} {u : Unit} {s t : SvmState} (h1 : loadU8 p o s = .ok x s)
    (h2 : SolanaM.require (x == k) e s = .ok u t) : s.readU8 (p + o) = k := by
  rw [← (load8_ok.mp h1).1]; exact eq_of_beq (require_ok.mp h2).1
theorem half_is {p o e : UInt64} {x k : UInt32} {u : Unit} {s t : SvmState} (h1 : loadU32 p o s = .ok x s)
    (h2 : SolanaM.require (x == k) e s = .ok u t) : s.readU32 (p + o) = k := by
  rw [← (load32_ok.mp h1).1]; exact eq_of_beq (require_ok.mp h2).1

theorem equal_is {p q e : UInt64} {o : Bool} {u : Unit} {s t : SvmState} (h1 : pubkeyEq p q s = .ok o s)
    (h2 : SolanaM.require o e s = .ok u t) : readPubkey s p = readPubkey s q := by
  have c := (require_ok.mp h2).1
  rw [((pubkeyEq_ok_iff ..).mp h1).1] at c
  exact of_decide_eq_true c

/-- The account belongs to the program whose id is at `owner`, has this length, and starts with this mark. -/
structure Formed (s : SvmState) (a owner size : UInt64) (magic : UInt32) : Prop where
  owned : readPubkey s (a + 40) = readPubkey s owner
  sized : s.readU64 (a + 80) = size
  marked : s.readU32 (a + 88 + 0) = magic

theorem form_ok {a owner size e : UInt64} {magic : UInt32} {u : Unit} {s t : SvmState}
    (h : requireForm a owner size magic e s = .ok u t) : Formed s a owner size magic := by
  unfold requireForm at h
  obtain ⟨_, h1, h⟩ := step h
  obtain ⟨_, h2, h⟩ := step h
  obtain ⟨_, h3, h⟩ := step h
  obtain ⟨_, h4, h⟩ := step h
  obtain ⟨_, h5, h⟩ := step h
  refine ⟨equal_is h1 h2, ?_, half_is h5 h⟩
  rw [← (len_ok.mp h3).1]; exact eq_of_beq (require_ok.mp h4).1

/-- `n` words from `p` on are zero. -/
def Zeros (s : SvmState) (p n : UInt64) : Prop := ∀ j : UInt64, j.toNat < n.toNat → s.readU64 (p + 8 * j) = 0

/-- The market after its first price: the mark is the price of the evidence, taken in this slot; both funding indices start there;
    nobody holds a position, nothing is owed, and there is no history. -/
structure FirstPriced (s : SvmState) (m price slot buffer : UInt64) : Prop where
  mark : s.readU64 (m + Mkt.markPrice) = price
  slot : s.readU64 (m + Mkt.lastOracleSlot) = slot
  long : s.readU64 (m + Mkt.kLong) = BIASED_ZERO + price * INDEX_PER_PRICE
  short : s.readU64 (m + Mkt.kShort) = BIASED_ZERO - price * INDEX_PER_PRICE
  premium : s.readU64 (m + Mkt.premiumEwma) = BIASED_ZERO
  funding : s.readU64 (m + Mkt.fundingOwed) = BIASED_ZERO
  exposure : Zeros s (m + Mkt.exposure) 6
  claims : Zeros s (m + Mkt.claims) 2
  history : Zeros s (m + Mkt.history) 6
  buffer : buffer ≤ s.readU64 (m + Mkt.buffer)

theorem first_price {m price slot buffer : UInt64} {u : Unit} {s t : SvmState} (h : checkFirstPrice m price slot buffer s = .ok u t) :
    FirstPriced s m price slot buffer := by
  unfold checkFirstPrice at h
  obtain ⟨_, h1, h⟩ := step h
  obtain ⟨_, h2, h⟩ := step h
  obtain ⟨_, h3, h⟩ := step h
  obtain ⟨_, h4, h⟩ := step h
  obtain ⟨_, h5, h⟩ := step h
  obtain ⟨_, h6, h⟩ := step h
  obtain ⟨_, h7, h⟩ := step h
  obtain ⟨_, h8, h⟩ := step h
  obtain ⟨_, h9, h⟩ := step h
  obtain ⟨_, h10, h⟩ := step h
  refine ⟨same_word h1, same_word h2, same_word h3, same_word h4, same_word h5, same_word h6, (LpStart.zero_ok h7).2,
    (LpStart.zero_ok h8).2, (LpStart.zero_ok h9).2, ?_⟩
  rw [← (load64_ok.mp h10).1]; exact of_decide_eq_true (require_ok.mp h).1

/-- The pool's portfolio: one of the Core that the release names, for this DEX, pool and matcher, with the whole capital free
    and no position in any of its places. -/
structure PortfolioStarts (s : SvmState) (arr r reserve : UInt64) : Prop where
  form : Formed s (s.readU64 (arr + 8 * 6)) (r + Rel.core) portfolioSize portfolioMagic
  dex : readPubkey s (s.readU64 (arr + 8 * 6) + 88 + Pfl.dex) = readPubkey s (s.readU64 (arr + 8 * 3) + 8)
  owner : readPubkey s (s.readU64 (arr + 8 * 6) + 88 + Pfl.owner) = readPubkey s (s.readU64 (arr + 8 * 2) + 8)
  matcher : readPubkey s (s.readU64 (arr + 8 * 6) + 88 + Pfl.matcher) = readPubkey s (s.readU64 (arr + 8 * 7) + 8)
  capital : s.readU64 (s.readU64 (arr + 8 * 6) + 88 + Pfl.capital) = reserve
  free : Zeros s (s.readU64 (arr + 8 * 6) + 88 + Pfl.totals) 3
  empty : Zeros s (s.readU64 (arr + 8 * 6) + 88 + Pfl.legs) 96

theorem acc_is {arr i v : UInt64} {s t : SvmState} (h : Verifier.acc arr i s = .ok v t) : v = s.readU64 (arr + 8 * i) := (load64_ok.mp h).1
theorem key_at {arr i v : UInt64} {s t : SvmState} (h : Verifier.keyAt arr i s = .ok v t) : v = s.readU64 (arr + 8 * i) + 8 := by
  unfold Verifier.keyAt at h
  obtain ⟨_, h1, h⟩ := step h
  rw [(pure_ok.mp h).1, acc_is h1]; rfl

theorem portfolio_starts {arr r reserve : UInt64} {u : Unit} {s t : SvmState} (h : checkPortfolio arr r reserve s = .ok u t) :
    PortfolioStarts s arr r reserve := by
  unfold checkPortfolio at h
  obtain ⟨_, a1, h⟩ := step h
  obtain ⟨_, h1, h⟩ := step h
  obtain ⟨p, a2, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, a3, h⟩ := step h
  obtain ⟨_, h3, h⟩ := step h
  obtain ⟨_, a4, h⟩ := step h
  obtain ⟨_, h4, h⟩ := step h
  obtain ⟨_, a5, h⟩ := step h
  obtain ⟨_, h5, h⟩ := step h
  obtain ⟨_, h6, h⟩ := step h
  obtain ⟨_, h7, last⟩ := step h
  obtain rfl := acc_is a1; obtain rfl := (data_read a2).1
  obtain rfl := key_at a3; obtain rfl := key_at a4; obtain rfl := key_at a5
  exact ⟨form_ok h1, (LpStart.same_ok h3).1, (LpStart.same_ok h4).1, (LpStart.same_ok h5).1, same_word h6, (LpStart.zero_ok h7).2,
    (LpStart.zero_ok last).2⟩

/-- The matcher account: one of the matcher program that the release names, for this pool's price adapter, portfolio and market,
    with the terms of the policy and nothing traded yet. -/
structure MatcherStarts (s : SvmState) (arr r marketId : UInt64) : Prop where
  form : Formed s (s.readU64 (arr + 8 * 7)) (r + Rel.matcher) matcherSize matcherMagic
  status : s.readU32 (s.readU64 (arr + 8 * 7) + 88 + Mtx.status) = 0
  answer : Zeros s (s.readU64 (arr + 8 * 7) + 88 + Mtx.answer) 6
  adapter : readPubkey s (s.readU64 (arr + 8 * 7) + 88 + Mtx.adapter) = readPubkey s (s.readU64 (arr + 8 * 8) + 8)
  rest : Zeros s (s.readU64 (arr + 8 * 7) + 88 + Mtx.adapter + 32) 7
  portfolio : readPubkey s (s.readU64 (arr + 8 * 7) + 88 + Mtx.portfolio) = readPubkey s (s.readU64 (arr + 8 * 6) + 8)
  market : s.readU64 (s.readU64 (arr + 8 * 7) + 88 + Mtx.marketId) = marketId
  spread : s.readU64 (s.readU64 (arr + 8 * 7) + 88 + Mtx.halfSpread) = Matcher.Policy.HALF_SPREAD_BPS
  skew : s.readU64 (s.readU64 (arr + 8 * 7) + 88 + Mtx.skew) = Matcher.Policy.SKEW_BPS
  slope : s.readU64 (s.readU64 (arr + 8 * 7) + 88 + Mtx.slope) = Matcher.Policy.ABOVE_CAPACITY_SLOPE_BPS

theorem matcher_starts {arr r marketId : UInt64} {u : Unit} {s t : SvmState} (h : checkMatcherTerms arr r marketId s = .ok u t) :
    MatcherStarts s arr r marketId := by
  unfold checkMatcherTerms at h
  obtain ⟨_, a1, h⟩ := step h
  obtain ⟨_, h1, h⟩ := step h
  obtain ⟨c, a2, h⟩ := step h
  obtain ⟨_, l3, h⟩ := step h
  obtain ⟨_, h3, h⟩ := step h
  obtain ⟨_, h4, h⟩ := step h
  obtain ⟨_, a5, h⟩ := step h
  obtain ⟨_, h5, h⟩ := step h
  obtain ⟨_, h6, h⟩ := step h
  obtain ⟨_, a7, h⟩ := step h
  obtain ⟨_, h7, h⟩ := step h
  obtain ⟨_, h8, h⟩ := step h
  obtain ⟨_, h9, h⟩ := step h
  obtain ⟨_, h10, last⟩ := step h
  obtain rfl := acc_is a1; obtain rfl := (data_read a2).1; obtain rfl := key_at a5; obtain rfl := key_at a7
  exact ⟨form_ok h1, half_is l3 h3, (LpStart.zero_ok h4).2, (LpStart.same_ok h5).1, (LpStart.zero_ok h6).2, (LpStart.same_ok h7).1,
    same_word h8, same_word h9, same_word h10, same_word last⟩

/-- The price adapter's account: one of the adapter program that the release names. It reads this price account of this feed program
    for this coin, and serves this market of this Core. -/
structure AdapterBound (s : SvmState) (arr r data bump marketId : UInt64) : Prop where
  form : Formed s (s.readU64 (arr + 8 * 8)) (r + Rel.adapter) adapterSize adapterMagic
  bump : (s.readU8 (s.readU64 (arr + 8 * 8) + 88 + Adp.oracleBump + 0)).toUInt64 = bump
  core : readPubkey s (s.readU64 (arr + 8 * 8) + 88 + Adp.core) = readPubkey s (r + Rel.core)
  market : readPubkey s (s.readU64 (arr + 8 * 8) + 88 + Adp.market) = readPubkey s (s.readU64 (arr + 8 * 5) + 8)
  feed : readPubkey s (s.readU64 (arr + 8 * 8) + 88 + Adp.feed) = readPubkey s (s.readU64 (arr + 8 * 1) + 8)
  feedOwner : readPubkey s (s.readU64 (arr + 8 * 8) + 88 + Adp.feedOwner) = readPubkey s (r + Rel.feedProgram)
  coin : readPubkey s (s.readU64 (arr + 8 * 8) + 88 + Adp.feedId) = readPubkey s (data + Dat.mint)
  dex : readPubkey s (s.readU64 (arr + 8 * 8) + 88 + Adp.dex) = readPubkey s (s.readU64 (arr + 8 * 3) + 8)
  marketId : s.readU64 (s.readU64 (arr + 8 * 8) + 88 + Adp.marketId) = marketId

theorem adapter_bound {arr r data bump marketId : UInt64} {u : Unit} {s t : SvmState}
    (h : checkAdapterBinding arr r data bump marketId s = .ok u t) : AdapterBound s arr r data bump marketId := by
  unfold checkAdapterBinding at h
  obtain ⟨_, a1, h⟩ := step h
  obtain ⟨_, h1, h⟩ := step h
  obtain ⟨a, a2, h⟩ := step h
  obtain ⟨_, l3, h⟩ := step h
  obtain ⟨_, h3, h⟩ := step h
  obtain ⟨_, h4, h⟩ := step h
  obtain ⟨_, a5, h⟩ := step h
  obtain ⟨_, h5, h⟩ := step h
  obtain ⟨_, a6, h⟩ := step h
  obtain ⟨_, h6, h⟩ := step h
  obtain ⟨_, h7, h⟩ := step h
  obtain ⟨_, h8, h⟩ := step h
  obtain ⟨_, a9, h⟩ := step h
  obtain ⟨_, h9, last⟩ := step h
  obtain rfl := acc_is a1; obtain rfl := (data_read a2).1; obtain rfl := key_at a5; obtain rfl := key_at a6; obtain rfl := key_at a9
  refine ⟨form_ok h1, ?_, (LpStart.same_ok h4).1, (LpStart.same_ok h5).1, (LpStart.same_ok h6).1, (LpStart.same_ok h7).1,
    (LpStart.same_ok h8).1, (LpStart.same_ok h9).1, same_word last⟩
  unfold byteAt at l3
  obtain ⟨_, l4, l3⟩ := step l3
  rw [← (load8_ok.mp l4).1, ← (pure_ok.mp l3).1]; exact eq_of_beq (require_ok.mp h3).1

/-- The adapter has read one price, the one of the evidence, and carries nothing else. -/
structure AdapterStarts (s : SvmState) (arr e price slot : UInt64) : Prop where
  kind : s.readU8 (s.readU64 (arr + 8 * 8) + 88 + Adp.feedType) = FEED_TYPE_PYTH
  quote : s.readU8 (s.readU64 (arr + 8 * 8) + 88 + Adp.quoteType) = 0
  flags : s.readU8 (s.readU64 (arr + 8 * 8) + 88 + Adp.flags) = FLAG_PINNED_FEED
  noQuoteFeed : Zeros s (s.readU64 (arr + 8 * 8) + 88 + Adp.quoteFeed) 12
  noQuote : Zeros s (s.readU64 (arr + 8 * 8) + 88 + Adp.quote) 7
  average : s.readU64 (s.readU64 (arr + 8 * 8) + 88 + Adp.average) = price
  moved : s.readU64 (s.readU64 (arr + 8 * 8) + 88 + Adp.movedAt) = slot
  seen : s.readU64 (s.readU64 (arr + 8 * 8) + 88 + Adp.baseSeen) = s.readU64 (e + Price.publishTime)
  price : s.readU64 (s.readU64 (arr + 8 * 8) + 88 + Adp.basePrice) = price
  conf : s.readU64 (s.readU64 (arr + 8 * 8) + 88 + Adp.baseConf) = s.readU64 (e + Price.conf)
  time : s.readU64 (s.readU64 (arr + 8 * 8) + 88 + Adp.baseTime) = s.readU64 (e + Price.publishTime)

theorem adapter_starts {arr e price slot : UInt64} {u : Unit} {s t : SvmState} (h : checkAdapterState arr e price slot s = .ok u t) :
    AdapterStarts s arr e price slot := by
  unfold checkAdapterState at h
  obtain ⟨a, a1, h⟩ := step h
  obtain ⟨_, l1, h⟩ := step h
  obtain ⟨_, h1, h⟩ := step h
  obtain ⟨_, l2, h⟩ := step h
  obtain ⟨_, h2, h⟩ := step h
  obtain ⟨_, l3, h⟩ := step h
  obtain ⟨_, h3, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, h4, h⟩ := step h
  obtain ⟨_, h5, h⟩ := step h
  obtain ⟨_, h6, h⟩ := step h
  obtain ⟨_, h7, h⟩ := step h
  obtain ⟨_, l8, h⟩ := step h
  obtain ⟨_, h8, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, h9, h⟩ := step h
  obtain ⟨_, l10, h⟩ := step h
  obtain ⟨_, h10, h⟩ := step h
  obtain ⟨_, l11, h⟩ := step h
  obtain ⟨_, h11, h⟩ := step h
  obtain rfl := (data_read a1).1
  obtain rfl := (load64_ok.mp l8).1; obtain rfl := (load64_ok.mp l10).1; obtain rfl := (load64_ok.mp l11).1
  exact ⟨byte_is l1 h1, byte_is l2 h2, byte_is l3 h3, (LpStart.zero_ok h4).2,
    (LpStart.zero_ok h5).2, same_word h6, same_word h7, same_word h8, same_word h9, same_word h10, same_word h11⟩

/-- **The market, the pool's portfolio and the matcher account together**, at one price and one slot. The market belongs to the DEX
    of account 3, its buffer to the pool, and nobody has an insurance authority. -/
theorem side_starts {arr r data values q : UInt64} {u : Unit} {s t : SvmState} (h : checkMarketSide arr r data values q s = .ok u t) :
    let m := s.readU64 (arr + 8 * 5) + 88
    FirstPriced s m (s.readU64 (s.readU64 (arr + 8 * 1) + 88 + Price.price)) (s.readU64 (values + 0)) (s.readU64 (data + Dat.buffer)) ∧
      readPubkey s (m + Mkt.dex) = readPubkey s (s.readU64 (arr + 8 * 3) + 8) ∧ Zeros s (m + Mkt.insuranceAuth) 4 ∧
      readPubkey s (m + Mkt.bufferAuth) = readPubkey s (s.readU64 (arr + 8 * 2) + 8) ∧
      PortfolioStarts s arr r (s.readU64 (data + Dat.capital)) ∧ MatcherStarts s arr r (s.readU64 (m + Mkt.marketId)) := by
  unfold checkMarketSide at h
  obtain ⟨_, a1, h⟩ := step h
  obtain ⟨_, a2, h⟩ := step h
  obtain ⟨_, l1, h⟩ := step h
  obtain ⟨_, l2, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, a3, h⟩ := step h
  obtain ⟨_, h3, h⟩ := step h
  obtain ⟨_, h4, h⟩ := step h
  obtain ⟨_, a5, h⟩ := step h
  obtain ⟨_, h5, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, l6, h⟩ := step h
  obtain ⟨_, h6, h⟩ := step h
  obtain ⟨_, l7, h⟩ := step h
  obtain ⟨_, h7, h⟩ := step h
  obtain ⟨_, l8, h⟩ := step h
  obtain ⟨_, h8, _⟩ := step h
  obtain rfl := (data_read a1).1; obtain rfl := (data_read a2).1; obtain rfl := key_at a3; obtain rfl := key_at a5
  obtain rfl := (load64_ok.mp l1).1; obtain rfl := (load64_ok.mp l2).1; obtain rfl := (load64_ok.mp l6).1
  obtain rfl := (load64_ok.mp l7).1; obtain rfl := (load64_ok.mp l8).1
  exact ⟨first_price h6, (LpStart.same_ok h3).1, (LpStart.zero_ok h4).2, (LpStart.same_ok h5).1, portfolio_starts h7, matcher_starts h8⟩

/-- The same price and slot in the price adapter's account. -/
theorem oracle_starts {arr r data found values : UInt64} {u : Unit} {s t : SvmState}
    (h : checkOracleSide arr r data found values s = .ok u t) :
    AdapterBound s arr r data (s.readU64 (found + 16)) (s.readU64 (s.readU64 (arr + 8 * 5) + 88 + Mkt.marketId)) ∧
      AdapterStarts s arr (s.readU64 (arr + 8 * 1) + 88) (s.readU64 (s.readU64 (arr + 8 * 1) + 88 + Price.price))
        (s.readU64 (values + 0)) := by
  unfold checkOracleSide at h
  obtain ⟨_, a1, h⟩ := step h
  obtain ⟨_, a2, h⟩ := step h
  obtain ⟨_, l1, h⟩ := step h
  obtain ⟨_, l2, h⟩ := step h
  obtain ⟨_, h1, h⟩ := step h
  obtain ⟨_, l3, h⟩ := step h
  obtain ⟨_, l4, last⟩ := step h
  obtain rfl := (data_read a1).1; obtain rfl := (data_read a2).1; obtain rfl := (load64_ok.mp l1).1
  obtain rfl := (load64_ok.mp l2).1; obtain rfl := (load64_ok.mp l3).1; obtain rfl := (load64_ok.mp l4).1
  exact ⟨adapter_bound h1, adapter_starts last⟩

/-- The numbers of the pool record: the market's, the evidence's price, and what was derived from it at `values` and `q`. -/
structure PoolNumbers (s : SvmState) (arr l values q : UInt64) : Prop where
  market : s.readU64 (l + Pool.marketId) = s.readU64 (s.readU64 (arr + 8 * 5) + 88 + Mkt.marketId)
  price : s.readU64 (l + Pool.migrationPrice) = s.readU64 (s.readU64 (arr + 8 * 1) + 88 + Price.price)
  depth : s.readU64 (l + Pool.migrationDepth) = s.readU64 (values + 8)
  slot : s.readU64 (l + Pool.graduatedSlot) = s.readU64 (values + 0)
  risk : s.readU64 (l + Pool.depthRisk) = s.readU64 (q + Qty.risk)
  base : s.readU64 (l + Pool.baseCapacity) = s.readU64 (q + Qty.base)

theorem pool_numbers {arr l data values q : UInt64} {u : Unit} {s t : SvmState} (h : checkPoolValues arr l data values q s = .ok u t) :
    PoolNumbers s arr l values q := by
  unfold checkPoolValues at h
  obtain ⟨e, a1, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, a2, h⟩ := step h
  obtain ⟨_, l2, h⟩ := step h
  obtain ⟨_, h2, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, l3, h⟩ := step h
  obtain ⟨_, h3, h⟩ := step h
  obtain ⟨_, l4, h⟩ := step h
  obtain ⟨_, h4, h⟩ := step h
  obtain ⟨_, l5, h⟩ := step h
  obtain ⟨_, h5, h⟩ := step h
  obtain ⟨_, l6, h⟩ := step h
  obtain ⟨_, h6, h⟩ := step h
  obtain ⟨_, l7, last⟩ := step h
  obtain rfl := (data_read a1).1; obtain rfl := (data_read a2).1
  obtain rfl := (load64_ok.mp l2).1; obtain rfl := (load64_ok.mp l3).1; obtain rfl := (load64_ok.mp l4).1
  obtain rfl := (load64_ok.mp l5).1; obtain rfl := (load64_ok.mp l6).1; obtain rfl := (load64_ok.mp l7).1
  exact ⟨same_word h2, same_word h3, same_word h4, same_word h5, same_word h6, same_word last⟩

/-- An escrow of the pool: an empty account of the Token program for this mint, set up and not frozen, that the pool alone may
    move: nobody has a delegation on it and nobody else can close it. -/
structure EscrowStarts (s : SvmState) (a mint authority : UInt64) : Prop where
  owned : readPubkey s (a + 40) = tokenProgram
  sized : s.readU64 (a + 80) = tokenSize
  open_ : s.readU8 (a + 88 + Tok.state) = 1
  mint : readPubkey s (a + 88) = readPubkey s mint
  authority : readPubkey s (a + 88 + Tok.owner) = readPubkey s authority
  empty : s.readU64 (a + 88 + Tok.amount) = 0
  delegate : Zeros s (a + 88 + Tok.delegate) 4
  delegated : s.readU64 (a + 88 + Tok.delegatedAmount) = 0
  native : s.readU64 (a + 88 + Tok.native) = 0
  close : Zeros s (a + 88 + Tok.close) 4

theorem escrow_starts {a mint authority errors : UInt64} {u : Unit} {s t : SvmState}
    (h : checkEscrow a mint authority errors s = .ok u t) : EscrowStarts s a mint authority := by
  obtain ⟨owned, sized, owner, empty⟩ := LpStart.escrow_ok h
  unfold checkEscrow at h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, l1, h⟩ := step h
  obtain ⟨_, h1, h⟩ := step h
  obtain ⟨_, h2, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, l3, h⟩ := step h
  obtain ⟨_, k3, h⟩ := step h
  obtain ⟨_, h3, h⟩ := step h
  obtain ⟨_, l4, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, h4, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, l5, h⟩ := step h
  have z3 := eq_of_beq (require_ok.mp h3).1
  have z4 := eq_of_beq (require_ok.mp h4).1
  rw [UInt64.or_eq_zero_iff] at z3 z4
  exact ⟨owned, sized, byte_is l1 h1, (LpStart.same_ok h2).1, owner, empty,
    fun j b => (LpStart.loop_zero l3 z3.1).2 j (Nat.zero_le _) b, (load64_ok.mp k3).1.symm.trans z3.2,
    (load64_ok.mp l4).1.symm.trans z4.1,
    fun j b => (LpStart.loop_zero l5 (eq_of_beq (require_ok.mp h).1)).2 j (Nat.zero_le _) b⟩

/-- **The four escrows of the pool.** They hold the deposits, the shares, the money of the release and the fees. -/
theorem escrows_start {arr r data : UInt64} {u : Unit} {s t : SvmState} (h : checkEscrows arr r data s = .ok u t) :
    EscrowStarts s (s.readU64 (arr + 8 * 9)) (r + Rel.quoteMint) (s.readU64 (arr + 8 * 2) + 8) ∧
      EscrowStarts s (s.readU64 (arr + 8 * 10)) (data + Dat.shareMint) (s.readU64 (arr + 8 * 2) + 8) ∧
      EscrowStarts s (s.readU64 (arr + 8 * 11)) (r + Rel.quoteMint) (s.readU64 (arr + 8 * 2) + 8) ∧
      EscrowStarts s (s.readU64 (arr + 8 * 12)) (r + Rel.quoteMint) (s.readU64 (arr + 8 * 2) + 8) := by
  unfold checkEscrows at h
  obtain ⟨_, k, h⟩ := step h
  obtain ⟨_, a1, h⟩ := step h
  obtain ⟨_, h1, h⟩ := step h
  obtain ⟨_, a2, h⟩ := step h
  obtain ⟨_, h2, h⟩ := step h
  obtain ⟨_, a3, h⟩ := step h
  obtain ⟨_, h3, h⟩ := step h
  obtain ⟨_, a4, last⟩ := step h
  obtain rfl := key_at k
  obtain rfl := acc_is a1; obtain rfl := acc_is a2; obtain rfl := acc_is a3; obtain rfl := acc_is a4
  exact ⟨escrow_starts h1, escrow_starts h2, escrow_starts h3, escrow_starts last⟩

/-- The price that a pool begins with: a record of the feed program that the release names, for this coin. -/
structure PriceRecord (s : SvmState) (a program mint : UInt64) : Prop where
  owned : readPubkey s (a + 40) = readPubkey s program
  sized : s.readU64 (a + 80) = priceSize
  coin : readPubkey s (a + 88 + Price.feedId) = readPubkey s mint

theorem price_record {a program mint e : UInt64} {s t : SvmState} (h : priceRecord a program mint s = .ok e t) :
    e = a + 88 ∧ PriceRecord s a program mint := by
  unfold priceRecord at h
  obtain ⟨_, h1, h⟩ := step h
  obtain ⟨_, h2, h⟩ := step h
  obtain ⟨_, l3, h⟩ := step h
  obtain ⟨_, h3, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, h4, h⟩ := step h
  refine ⟨(pure_ok.mp h).1, equal_is h1 h2, ?_, (LpStart.same_ok h4).1⟩
  rw [← (len_ok.mp l3).1]; exact eq_of_beq (require_ok.mp h3).1

/-- The price is recent: signed at most `EVIDENCE_MAX_AGE_SLOTS` before the clock's slot and never after it, and published neither
    too long before nor too far after the clock's time. -/
structure Fresh (s : SvmState) (e clock : UInt64) : Prop where
  signed : s.readU64 (e + Price.signedSlot) ≤ s.readU64 (clock + 0)
  recent : s.readU64 (clock + 0) - s.readU64 (e + Price.signedSlot) ≤ Policy.EVIDENCE_MAX_AGE_SLOTS
  published : (s.readU64 (clock + 32) - s.readU64 (e + Price.publishTime) ≤ Policy.EVIDENCE_MAX_AGE_SECONDS) ∨
    s.readU64 (e + Price.publishTime) - s.readU64 (clock + 32) ≤ Policy.EVIDENCE_MAX_FUTURE_SECONDS

theorem fresh {e clock : UInt64} {u : Unit} {s t : SvmState} (h : requireFresh e clock s = .ok u t) : Fresh s e clock := by
  unfold requireFresh at h
  obtain ⟨_, l1, h⟩ := step h
  obtain ⟨_, l2, h⟩ := step h
  obtain ⟨_, h1, h⟩ := step h
  obtain ⟨_, h2, h⟩ := step h
  obtain ⟨_, l3, h⟩ := step h
  obtain ⟨_, l4, last⟩ := step h
  obtain rfl := (load64_ok.mp l1).1; obtain rfl := (load64_ok.mp l2).1
  obtain rfl := (load64_ok.mp l3).1; obtain rfl := (load64_ok.mp l4).1
  refine ⟨of_decide_eq_true (require_ok.mp h1).1, of_decide_eq_true (require_ok.mp h2).1, ?_⟩
  split at last
  · exact .inl (of_decide_eq_true (require_ok.mp last).1)
  · exact .inr (of_decide_eq_true (require_ok.mp last).1)

/-- The price is within the policy's bounds, and its confidence interval is narrow enough. -/
structure Eligible (s : SvmState) (e : UInt64) : Prop where
  floor : Policy.PRICE_MIN ≤ s.readU64 (e + Price.price)
  top : s.readU64 (e + Price.price) ≤ Policy.PRICE_MAX
  within : s.readU64 (e + Price.conf) ≤ s.readU64 (e + Price.price)
  narrow : s.readU64 (e + Price.conf) * Policy.BPS ≤ s.readU64 (e + Price.price) * Policy.MAX_CONF_BPS

theorem eligible {e : UInt64} {u : Unit} {s t : SvmState} (h : requireEligible e s = .ok u t) : Eligible s e := by
  unfold requireEligible at h
  obtain ⟨_, l1, h⟩ := step h
  obtain ⟨_, h1, h⟩ := step h
  obtain ⟨_, l2, last⟩ := step h
  obtain rfl := (load64_ok.mp l1).1; obtain rfl := (load64_ok.mp l2).1
  have a := (require_ok.mp h1).1
  have b := (require_ok.mp last).1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at a b
  exact ⟨a.1, a.2, b.1, b.2⟩

/-- What an accepted check of the evidence has read: the price account that the data name, a recent price within the bounds. -/
theorem evidence_starts {arr r data clock out v : UInt64} {s t : SvmState} (h : checkEvidence arr r data clock out s = .ok v t) :
    let a := s.readU64 (arr + 8 * 1)
    readPubkey s (a + 8) = readPubkey s (data + Dat.priceKey) ∧ PriceRecord s a (r + Rel.feedProgram) (data + Dat.mint) ∧
      Eligible s (a + 88) ∧ s.readU64 (a + 88 + Price.settled) = 1 ∧ Fresh s (a + 88) clock := by
  unfold checkEvidence at h
  obtain ⟨_, a1, h⟩ := step h
  obtain ⟨_, h1, h⟩ := step h
  obtain ⟨_, a2, h⟩ := step h
  obtain ⟨_, h2, h⟩ := step h
  obtain ⟨_, h3, h⟩ := step h
  obtain ⟨_, l4, h⟩ := step h
  obtain ⟨_, h4, h⟩ := step h
  obtain ⟨_, h5, _⟩ := step h
  obtain rfl := key_at a1; obtain rfl := acc_is a2
  obtain ⟨e, record⟩ := price_record h2
  subst e
  exact ⟨(LpStart.same_ok h1).1, record, eligible h3, (load64_ok.mp l4).1.symm.trans (eq_of_beq (require_ok.mp h4).1), fresh h5⟩

/-- **A pool never begins with more quote than shares**: at most one quote atom per share atom, and not without capital. -/
theorem supply_covers {data : UInt64} {u : Unit} {s t : SvmState} (h : checkSupply data s = .ok u t) :
    s.readU64 (data + Dat.capital) ≠ 0 ∧ s.readU64 (data + Dat.capital) ≤ s.readU64 (data + Dat.supply) := by
  unfold checkSupply at h
  obtain ⟨_, l1, h⟩ := step h
  obtain ⟨_, h1, h⟩ := step h
  obtain ⟨_, l2, last⟩ := step h
  obtain rfl := (load64_ok.mp l1).1; obtain rfl := (load64_ok.mp l2).1
  have a := (require_ok.mp h1).1
  exact ⟨by simpa using a, of_decide_eq_true (require_ok.mp last).1⟩

/-- The interface and the schema that a release must be made for. -/
theorem release_versions {arr data : UInt64} {u : Unit} {s t : SvmState} (h : assertRelease arr data s = .ok u t) :
    s.readU16 (data + 1) = VERIFIER_INTERFACE ∧ s.readU64 (data + 3) = SCHEMA := by
  unfold assertRelease at h
  obtain ⟨_, l1, h⟩ := step h
  obtain ⟨_, h1, h⟩ := step h
  obtain ⟨_, l2, h⟩ := step h
  obtain ⟨_, h2, h⟩ := step h
  obtain rfl := (load16_ok.mp l1).1; obtain rfl := (load64_ok.mp l2).1
  exact ⟨eq_of_beq (require_ok.mp h1).1, eq_of_beq (require_ok.mp h2).1⟩

/-- **Each bump at the end of the data is the one that the search found**: `found` is what `canonical`, `numberedBump` or
    `matcherBump` returned for that address. -/
theorem tail_bump {data i found : UInt64} {u : Unit} {s t : SvmState} (h : requireTailBump data i found s = .ok u t) :
    (s.readU8 (data + (Dat.bumps + i))).toUInt64 = found ∧ t = s := by
  unfold requireTailBump byteAt at h
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  obtain ⟨_, _, h2, h1⟩ := bind_ok.mp h1
  obtain ⟨e2, z2⟩ := load8_ok.mp h2
  rw [z2] at h1
  obtain ⟨e1, z1⟩ := pure_ok.mp h1
  rw [z1] at h
  obtain ⟨c, z⟩ := require_ok.mp h
  rw [e1, e2, UInt64.add_zero] at c
  exact ⟨eq_of_beq c, z⟩

end PerpUpG0004.VerifierAccounts
