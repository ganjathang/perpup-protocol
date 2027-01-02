-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import MatcherRoom
import Percolator.Core.Proofs.KernelRecords
import Percolator.Core.Proofs.TradeExamples

/-! The premises of the theorems that a close is quoted can all hold at once. In a market at 100 USDC the pool is short one
coin and a trader long one. The trader sells it, at an old price and without a recorded look. The accounts are those that
upstream's examples of trades start from, and the pool's numbers are chosen; that a market comes into this state is not
shown. -/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText (legsIn position)
open Percolator.Core.Proofs.TradeExamples Percolator.Core.Proofs.KernelRecords

namespace PerpUpG0004.Matcher.Example

open PerpUpG0004.Matcher PerpUpG0004.Matcher.Policy PerpUpG0004.Matcher.Proofs

def accounts : List ChainAcct :=
  [dex, buyer, seller, market 11 1 1000000 1000000 2 0 0, market 12 2 1000000 1000000 2 0 0, market 13 3 0 0 1 20000000 20000000]
def chain : Chain := WitnessAuto.mkChain 1 accounts

/-- A pool of 1,000 USDC with a half-spread of 0.1%, and the ceiling of the market. -/
def pool : Pool :=
  { money := 1000000000, depth := 1000000000, halfSpread := 10, skew := 10, slope := 100, maxOi := 1000000000000,
    baseCapacity := 1000000 }
/-- The trader sells one coin to the pool, which is short one. -/
def close : Ask :=
  { takerBuys := 0, oldPrice := 1, makerSide := 2, qty := 1000000, mark := 100000000, bandBps := 100,
    makerContracts := 1000000, checked := 0, gapBps := 0, lookPrice := 0, lookNow := 0, lookRecent := 0, follower := 0,
    high := 0, low := 0 }

theorem settings : SettingsFit pool := fits_of (by decide)
theorem reduces : Reduces close := by decide
theorem valid : Valid close := ⟨by decide, by decide, by decide, by decide, .inl reduces⟩

/-- **The premises of `reduce_always_quoted` and `silent_pays_mark` hold of this close**: it is quoted whole and, as its
price is old, exactly at the mark. -/
theorem close_quoted : ∃ r, (quote pool close).eval = .ok r ∧ r.qty = 1000000 ∧ r.price = 100000000 := by
  obtain ⟨r, ok, qty, -, mark⟩ := silent_pays_mark pool close settings valid reduces rfl rfl
  exact ⟨r, ok, UInt64.toNat_inj.mp qty, mark (by decide)⟩

/-! ### The records of Core -/

theorem isMarket {k : Pubkey} (h : MarketOf chain (key 1) (key 10) k) : k ∈ [key 11, key 12, key 13] := by
  obtain ⟨a, mem, rfl⟩ := listed h.1
  have all : ∀ a ∈ accounts, MarketOf chain (key 1) (key 10) a.key → a.key ∈ [key 11, key 12, key 13] := by kernel_facts
  exact all a mem h

theorem isPortfolio {k : Pubkey} (h : PortfolioOf chain (key 1) (key 10) k) : k = key 20 ∨ k = key 21 := by
  obtain ⟨a, mem, rfl⟩ := listed h.1
  have all : ∀ a ∈ accounts, PortfolioOf chain (key 1) (key 10) a.key → a.key = key 20 ∨ a.key = key 21 := by kernel_facts
  exact all a mem h

/-- What is always true of Core's records is true of these. -/
theorem sane : Sane chain (key 1) (key 10) :=
  sane_of (fun _ => isMarket) (fun _ => isPortfolio) (by kernel_facts) (by kernel_facts) (by kernel_facts) (by kernel_facts)
    (by kernel_facts) (by kernel_facts [Limits]) (by decide +kernel)

/-- The pool is short one coin, the trader long one. -/
theorem positions_are : position chain (key 20) (key 11) = -1000000 ∧ position chain (key 21) (key 11) = 1000000 := by
  kernel_facts [position, legsIn, contracts]

/-- **The premises of `close_has_room` hold of it too**: it is not refused for its quantity. -/
theorem close_finds_room : (quote pool close).eval ≠ .error PErr.oiLimitExceeded :=
  (close_has_room pool close settings valid (k := key 11) (p := key 20) (t := key 21) sane (by kernel_facts) (by kernel_facts)
    (by decide) (by kernel_facts) (by kernel_facts) (by kernel_facts)
    (by rw [positions_are.1]; exact ⟨rfl, by decide, by decide⟩) (by rw [positions_are.2]; decide)).1

end PerpUpG0004.Matcher.Example
