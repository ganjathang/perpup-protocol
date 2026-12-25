-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import PerpUpG0004.Bytes
import PerpUpG0004.Core
import PerpUpG0004.EmitTables
import Percolator.Core.Audit.ClearPosition
import Percolator.Core.Audit.OwnerOps
import Percolator.Core.Audit.Portfolio
import Percolator.Core.Audit.TradeOp11
import Percolator.Core.Audit.TradeOp23
import Percolator.Core.Audit.Cranks
import Percolator.Core.Audit.CreateMarket
import Percolator.Core.Audit.InitDex
import Percolator.Core.Audit.PayIn
import Percolator.Core.Audit.PotPayout
import Percolator.Core.Audit.Resolve
import Percolator.Core.Audit.Takeover
import Percolator.Core.Audit.Trade
import Percolator.Core.Audit.WithdrawCollateral
import Percolator.Oracles.Audit.AdapterCrank

/-!
Upstream's own statements about each call read instruction data with a decoder. Each theorem here says that the
decoder reads from our bytes what we put in, for every value.
-/
set_option autoImplicit false

namespace PerpUpG0004.Core.Data
open LeanSVM LeanSVM.Verify Percolator.Core.Audit PerpUpG0004.Bytes PerpUpG0004.Core
open Percolator.Core.Audit.Resolve (ClaimCall)

theorem amount_read (op : UInt8) (v : UInt64) : byteArrayReadU64 (data (amount op v)) 1 = v := by
  simpa [amount] using readU64_at [op] [] v 1 rfl

theorem vaultSeeds_upstream (dex : Pubkey) : vaultSeeds dex = InitDex.vaultSeeds dex := rfl

theorem initDex_read (d : InitDex.Call) (flag : UInt8) (h : d.ix = data (initDex flag)) :
    d.allowFreeze = flag ∧ d.ix.size = 2 := by
  rw [InitDex.Call.allowFreeze, h]
  exact ⟨Bytes.read _ 1, rfl⟩

theorem createMarket_size (t : Terms) : (createMarket t).length = 209 := by
  rfl

theorem createMarket_read (d : CreateMarket.Call) (t : Terms) (h : d.ix = data (createMarket t)) :
    d.terms = t := by
  have number : ∀ (pre post : List UInt8) (v : UInt64) (n : Nat), pre.length = n →
      createMarket t = pre ++ (u64ToLeBytes v ++ post) → byteArrayReadU64 d.ix n = v := by
    intro pre post v n len same
    rw [h, same, readU64_at pre post v n len]
  have key : ∀ (pre post : List UInt8) (k : Pubkey) (n : Nat), pre.length = n →
      createMarket t = pre ++ (pubkeyToBytes k ++ post) → byteArrayReadPubkey d.ix n = k := by
    intro pre post k n len same
    rw [h, same, readPubkey_at pre post k n len]
  let head := [Percolator.IxOp.createMarket]
  let numbers := [t.imBps, t.mmBps, t.liqFeeBps, t.tradeFeeBps, t.maxMoveBps, t.maxOi, t.maxStaleness, t.minMm,
    t.fundingCfg, t.maxFrontBps]
  let keys := [t.rewardRecipient, t.insuranceAuth, t.bufferAuth, t.rentTo]
  have at_ : ∀ i (hi : i < 10), byteArrayReadU64 d.ix (1 + 8 * i) = numbers[i]'hi := by
    intro i hi
    refine number (head ++ (numbers.take i).flatMap u64ToLeBytes)
      ((numbers.drop (i + 1)).flatMap u64ToLeBytes ++ keys.flatMap pubkeyToBytes) _ _ ?_ ?_
    all_goals
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => rfl
  have keyAt : ∀ i (hi : i < 4), byteArrayReadPubkey d.ix (81 + 32 * i) = keys[i]'hi := by
    intro i hi
    refine key (head ++ numbers.flatMap u64ToLeBytes ++ (keys.take i).flatMap pubkeyToBytes)
      ((keys.drop (i + 1)).flatMap pubkeyToBytes) _ _ ?_ ?_
    all_goals
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  unfold CreateMarket.Call.terms
  rw [show byteArrayReadU64 d.ix 1 = t.imBps from at_ 0 (by omega),
    show byteArrayReadU64 d.ix 9 = t.mmBps from at_ 1 (by omega),
    show byteArrayReadU64 d.ix 17 = t.liqFeeBps from at_ 2 (by omega),
    show byteArrayReadU64 d.ix 25 = t.tradeFeeBps from at_ 3 (by omega),
    show byteArrayReadU64 d.ix 33 = t.maxMoveBps from at_ 4 (by omega),
    show byteArrayReadU64 d.ix 41 = t.maxOi from at_ 5 (by omega),
    show byteArrayReadU64 d.ix 49 = t.maxStaleness from at_ 6 (by omega),
    show byteArrayReadU64 d.ix 57 = t.minMm from at_ 7 (by omega),
    show byteArrayReadU64 d.ix 65 = t.fundingCfg from at_ 8 (by omega),
    show byteArrayReadU64 d.ix 73 = t.maxFrontBps from at_ 9 (by omega),
    show byteArrayReadPubkey d.ix 81 = t.rewardRecipient from keyAt 0 (by omega),
    show byteArrayReadPubkey d.ix 113 = t.insuranceAuth from keyAt 1 (by omega),
    show byteArrayReadPubkey d.ix 145 = t.bufferAuth from keyAt 2 (by omega),
    show byteArrayReadPubkey d.ix 177 = t.rentTo from keyAt 3 (by omega)]

/-- Op 4. -/
theorem price_read (d : Cranks.Price) (v : UInt64) (h : d.ix = data (amount Percolator.IxOp.updateOracle v)) :
    d.new = v := by
  rw [Cranks.Price.new, h, amount_read]

/-- The data the adapter passes to Core is our Op 4. -/
theorem price_adapter (v : UInt64) :
    amount Percolator.IxOp.updateOracle v = Percolator.Oracles.Audit.AdapterCrank.request v := rfl

/-- Ops 6, 8 and 24. -/
theorem payIn_read (kind : PayIn.Goal) (d : PayIn.Call kind) (v : UInt64) (h : d.ix = data (amount kind.op v)) :
    d.amount = v := by
  rw [PayIn.Call.amount, h, amount_read]

/-- Op 7. -/
theorem withdraw_read (d : Withdraw.Call) (v : UInt64)
    (h : d.ix = data (amount Percolator.IxOp.withdrawCollateral v)) : d.amount = v := by
  rw [Withdraw.Call.amount, h, amount_read]

/-- Ops 9, 21 and 25. -/
theorem payOut_read (pot : PotPayout.Pot) (d : PotPayout.Call pot) (v : UInt64) (h : d.ix = data (amount pot.op v)) :
    d.asked = v := by
  rw [PotPayout.Call.asked, h, amount_read]

/-- Op 17. -/
theorem claim_read (d : ClaimCall) (place : UInt8) (h : d.ix = data (claimResolved place)) :
    d.index = place.toNat := by
  simp [ClaimCall.index, h, claimResolved, Bytes.read]

private theorem length_flatMap {α : Type} (f : α → List UInt8) (width : Nat) (each : ∀ x, (f x).length = width) :
    ∀ l : List α, (l.flatMap f).length = width * l.length
  | [] => rfl
  | x :: rest => by
    rw [List.flatMap_cons, List.length_append, each, length_flatMap f width each rest, List.length_cons,
      Nat.mul_succ, Nat.add_comm]

private theorem split {α : Type} (l : List α) (i : Nat) (hi : i < l.length) (f : α → List UInt8) :
    l.flatMap f = (l.take i).flatMap f ++ (f l[i] ++ (l.drop (i + 1)).flatMap f) := by
  rw [← List.flatMap_cons, List.getElem_cons_drop, ← List.flatMap_append, List.take_append_drop]

/-- Op 15: the quantity that upstream reads for passed market `i`. -/
theorem takeover_read (quantities : List UInt64) (i : Nat) (hi : i < quantities.length) :
    byteArrayReadU64 (data (takeover quantities)) (1 + 8 * i) = quantities[i] := by
  have length : (Percolator.IxOp.takeover :: (quantities.take i).flatMap u64ToLeBytes).length = 1 + 8 * i := by
    rw [List.length_cons, length_flatMap u64ToLeBytes 8 (fun _ => rfl), List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hi), Nat.add_comm]
  have whole := split quantities i hi u64ToLeBytes
  rw [takeover, whole, ← List.cons_append]
  exact readU64_at _ ((quantities.drop (i + 1)).flatMap u64ToLeBytes) quantities[i] _ length

/-- What upstream reads for passed market `i` of a trade, under either operation. -/
theorem lines_read (op : UInt8) (orders : List Order) (markets : List Pubkey) (i : Nat) (hi : i < orders.length)
    (hm : markets.length = orders.length) :
    let line := (TradeText.orders markets (data (op :: orders.flatMap Order.bytes)))[i]?
    line.map (fun o => (o.flag1, o.flag2, o.qty, o.price)) =
      some (orders[i].buyerOnlyReduces, orders[i].sellerOnlyReduces, orders[i].qty, orders[i].price) := by
  have width : ∀ o : Order, o.bytes.length = 18 := fun _ => rfl
  have length : (op :: (orders.take i).flatMap Order.bytes).length = 1 + 18 * i := by
    rw [List.length_cons, length_flatMap Order.bytes 18 width, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hi), Nat.add_comm]
  have whole : (op :: orders.flatMap Order.bytes) = (op :: (orders.take i).flatMap Order.bytes) ++
      (orders[i].bytes ++ (orders.drop (i + 1)).flatMap Order.bytes) := by
    rw [split orders i hi Order.bytes, List.cons_append]
  generalize hpre : op :: (orders.take i).flatMap Order.bytes = pre at length whole
  generalize (orders.drop (i + 1)).flatMap Order.bytes = post at whole
  generalize orders[i] = o at whole ⊢
  have flags : ∀ b : Bool, (b.toUInt8 ≠ 0) = (b = true) := by decide
  have first : byteArrayRead (data (op :: orders.flatMap Order.bytes)) (1 + 18 * i) = o.buyerOnlyReduces.toUInt8 := by
    have := read_skip pre (o.bytes ++ post) 0 _ length
    rw [Nat.add_zero] at this
    rw [whole, this, Bytes.read]
    rfl
  have second : byteArrayRead (data (op :: orders.flatMap Order.bytes)) (1 + 18 * i + 1) = o.sellerOnlyReduces.toUInt8 := by
    rw [whole, read_skip pre (o.bytes ++ post) 1 _ length, Bytes.read]
    rfl
  have qty : byteArrayReadU64 (data (op :: orders.flatMap Order.bytes)) (1 + 18 * i + 2) = o.qty := by
    rw [whole, readU64_skip pre (o.bytes ++ post) 2 _ length]
    have := readU64_at [o.buyerOnlyReduces.toUInt8, o.sellerOnlyReduces.toUInt8] (u64ToLeBytes o.price ++ post) o.qty 2 rfl
    simpa [Order.bytes] using this
  have price : byteArrayReadU64 (data (op :: orders.flatMap Order.bytes)) (1 + 18 * i + 10) = o.price := by
    rw [whole, readU64_skip pre (o.bytes ++ post) 10 _ length]
    have := readU64_at ([o.buyerOnlyReduces.toUInt8, o.sellerOnlyReduces.toUInt8] ++ u64ToLeBytes o.qty) post
      o.price 10 rfl
    simpa [Order.bytes] using this
  have inside : i < markets.length := hm ▸ hi
  simp [TradeText.orders, inside, first, second, qty, price]
  cases o.buyerOnlyReduces <;> cases o.sellerOnlyReduces <;> decide

/-- Op 11. -/
theorem trade_read (orders : List Order) (markets : List Pubkey) (i : Nat) (hi : i < orders.length)
    (hm : markets.length = orders.length) :
    let line := (TradeText.orders markets (data (trade orders)))[i]?
    line.map (fun o => (o.flag1, o.flag2, o.qty, o.price)) =
      some (orders[i].buyerOnlyReduces, orders[i].sellerOnlyReduces, orders[i].qty, orders[i].price) :=
  lines_read _ orders markets i hi hm

/-- Op 23: only reduce, the taker's side, the largest quantity and the limit price. -/
theorem tradeWithMatcher_read (orders : List MatcherOrder) (markets : List Pubkey) (i : Nat) (hi : i < orders.length)
    (hm : markets.length = orders.length) :
    let line := (TradeText.orders markets (data (tradeWithMatcher orders)))[i]?
    line.map (fun o => (o.flag1, o.flag2, o.qty, o.price)) =
      some (orders[i].onlyReduces, orders[i].takerBuys, orders[i].qty, orders[i].limit) := by
  have := lines_read Percolator.IxOp.tradeWithMatcher (orders.map MatcherOrder.line) markets i
    (by rwa [List.length_map]) (by rw [List.length_map, hm])
  simpa [tradeWithMatcher, MatcherOrder.line] using this

end PerpUpG0004.Core.Data

/-! The account names of each call are those of upstream's account tables. -/
namespace PerpUpG0004.Core.Accounts

private abbrev names (accounts : List PerpUpG0004.Meta) := accounts.map (·.name)

theorem initDex_names : names initDex = upstreamAccounts% Percolator.Core.Impl.InitDexAcc := rfl
theorem createMarket_names : names createMarket = upstreamAccounts% Percolator.Core.Impl.CreateMarket.Create := rfl
theorem updateOracle_names : names updateOracle = upstreamAccounts% Percolator.Core.Impl.NewPrice.Oracle := rfl
theorem initPortfolio_names : names initPortfolio = upstreamAccounts% Percolator.Core.Impl.NewPortfolio.Init := rfl
theorem deposit_names : names deposit = upstreamAccounts% Percolator.Core.Impl.Deposit.Deposit := rfl
theorem potPayout_names : names potPayout = upstreamAccounts% Percolator.Core.Impl.PotPayout.PotPayout := rfl
theorem withdraw_names :
    names (withdrawCollateral 0) = upstreamAccounts% Percolator.Core.Impl.Withdraw.Withdraw := rfl
theorem walk_names : names (walk 0) = upstreamAccounts% Percolator.Core.Audit.PortfolioText.Accounts := rfl
theorem trade_names : names (trade 0) = upstreamAccounts% Percolator.Core.Audit.TradeOp11.Accounts := rfl
theorem takeover_names : names (takeover 0) = upstreamAccounts% Percolator.Core.Audit.TakeoverText.Accounts := rfl
theorem tradeWithMatcher_names :
    names (tradeWithMatcher 0) = upstreamAccounts% Percolator.Core.Audit.TradeOp23.Accounts := rfl
theorem clearPosition_names : names clearPosition = upstreamAccounts% Percolator.Core.Impl.ClearPosition.Clear := rfl
theorem startWindDown_names : names startWindDown = upstreamAccounts% Percolator.Core.Impl.StartWindDown.Down := rfl
theorem resolve_names : names resolve = upstreamAccounts% Percolator.Core.Impl.Resolve.Resolve := rfl
theorem claimResolved_names : names claimResolved = upstreamAccounts% Percolator.Core.Impl.Claim.Claim := rfl
theorem closePortfolio_names :
    names closePortfolio = upstreamAccounts% Percolator.Core.Impl.ClosePortfolio.ClosePortfolio := rfl
theorem closeMarket_names : names closeMarket = upstreamAccounts% Percolator.Core.Impl.CloseMarket.CloseMarket := rfl
theorem setMatcher_names : names setMatcher = upstreamAccounts% Percolator.Core.Impl.SetMatcher.SetMatcher := rfl

end PerpUpG0004.Core.Accounts
