-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import Lean.Data.Json
import PerpUpG0004.CoreProofs
import PerpUpG0004.EmitTables
import PerpUpG0004.OracleAdapterProofs
import PerpUpG0004.Token

/-!
Writes what the client and the harness check themselves against: the layouts and constants of `Core.lean`,
`OracleAdapter.lean` and `Token.lean`, and the instruction data of one full life of two markets, as Lean encodes it.
The keys inside that data are those of the harness, read from the file named by `PERPUP_KEYS`.
-/
set_option autoImplicit false

open Lean LeanSVM LeanSVM.Verify
open PerpUpG0004 PerpUpG0004.Emit
open PerpUpG0004.Core (Terms)

private def table (size : Nat) (fields : List (String × String × Nat)) : Json :=
  Json.mkObj [("size", size), ("fields", Json.mkObj (fields.map fun (name, type, at_) => (name, toJson (type, at_))))]

open PerpUpG0004.Token in
private def tokenAccount : Json := table accountSize
  [("mint", "key", mintOff), ("owner", "key", ownerOff), ("amount", "u64", amountOff),
   ("delegateTag", "u32", delegateTagOff), ("delegate", "key", delegateOff), ("state", "u8", stateOff),
   ("nativeTag", "u32", nativeTagOff), ("nativeReserve", "u64", nativeReserveOff),
   ("delegatedAmount", "u64", delegatedAmountOff), ("closeAuthorityTag", "u32", closeAuthorityTagOff),
   ("closeAuthority", "key", closeAuthorityOff)]

open PerpUpG0004.Token in
private def mint : Json := table mintSize
  [("supply", "u64", mintSupplyOff), ("decimals", "u8", mintDecimalsOff), ("initialized", "u8", mintInitializedOff),
   ("freezeTag", "u32", mintFreezeTagOff)]

private def layouts : Json := Json.mkObj [
  ("dex", layout% PerpUpG0004.Core.Dex Percolator.Rec.Dex),
  ("market", layout% PerpUpG0004.Core.Market Percolator.Rec.Market),
  ("portfolio", layout% PerpUpG0004.Core.Portfolio Percolator.Rec.Portfolio),
  ("leg", layout% PerpUpG0004.Core.Leg Percolator.Rec.Leg),
  ("adapter", layout% PerpUpG0004.OracleAdapter.Adapter Percolator.Oracle.Rec.Adapter),
  ("tokenAccount", tokenAccount), ("mint", mint)]

private def constants : Json := Json.mkObj [
  ("core", values% PerpUpG0004.Core POS_SCALE ADL_ONE ADL_MIN K_SCALE BPS_DEN K_ZERO MAX_PRICE MAX_OI
    MAX_MKT_NOTIONAL MAX_RAW MAX_STALENESS MAX_LEGS SLOTS_PER_8H PREM_ZERO PREM_FULL MAX_FUND_8H_BPS MAGIC_DEX
    MAGIC_MARKET MAGIC_PORTFOLIO MAGIC_CLOSED TAG_DEX_VAULT STATUS_ACTIVE STATUS_WINDDOWN STATUS_RESOLVED
    STATUS_TOMBSTONED SIDE_FLAT SIDE_LONG SIDE_SHORT),
  ("portfolio", values% PerpUpG0004.Core.Portfolio accountSize),
  ("errors", family% PerpUpG0004.Core.PErr Percolator.PErr),
  ("operations", family% PerpUpG0004.Core.IxOp Percolator.IxOp),
  ("adapter", values% PerpUpG0004.OracleAdapter MAGIC_ADAPTER TAG_ORAC_AUTH MAX_ORACLE_STALENESS FEED_CUSTOM
    FEED_PYTH_V2 FEED_CHAINLINK FEED_SWITCHBOARD DISC_PYTH_V2 FLAG_HAS_QUOTE FLAG_PIN_FID FLAG_PIN_QFID
    FLAG_HYBRID_AH),
  ("adapterErrors", family% PerpUpG0004.OracleAdapter.OErr Percolator.OracleAdapter.OErr),
  ("adapterOperations", values% PerpUpG0004.OracleAdapter.Data OP_INIT OP_CRANK OP_RECORD),
  ("price", family% PerpUpG0004.OracleAdapter.PythOff Percolator.OracleAdapter.PythOff)]

private def number (v : UInt64) : Json := toString v.toNat
private def key (k : Pubkey) : Json := hex (pubkeyToBytes k)

private def meta_ (a : PerpUpG0004.Meta) : Json := Json.arr #[a.name, a.signer, a.writable]

private def call (name kind : String) (args : List (String × Json)) (data : List UInt8)
    (accounts : List PerpUpG0004.Meta) : Json :=
  Json.mkObj [("name", name), ("call", kind), ("args", Json.mkObj args), ("data", hex data),
    ("accounts", Json.arr (accounts.map meta_).toArray)]

private def amountCall (name kind : String) (op : UInt8) (v : UInt64) (accounts : List PerpUpG0004.Meta) : Json :=
  call name kind [("amount", number v)] (Core.Data.amount op v) accounts

private def bareCall (name kind : String) (op : UInt8) (accounts : List PerpUpG0004.Meta) : Json :=
  call name kind [] (Core.Data.bare op) accounts

private def marketCall (name : String) (t : Terms) : Json :=
  call name "createMarket"
    [("imBps", number t.imBps), ("mmBps", number t.mmBps), ("liqFeeBps", number t.liqFeeBps),
     ("tradeFeeBps", number t.tradeFeeBps), ("maxMoveBps", number t.maxMoveBps), ("maxOi", number t.maxOi),
     ("maxStaleness", number t.maxStaleness), ("minMm", number t.minMm), ("fundingCfg", number t.fundingCfg),
     ("maxFrontBps", number t.maxFrontBps), ("rewardRecipient", key t.rewardRecipient),
     ("insuranceAuth", key t.insuranceAuth), ("bufferAuth", key t.bufferAuth), ("rentTo", key t.rentTo)]
    (Core.Data.createMarket t) Core.Accounts.createMarket

private def tradeCall (name : String) (orders : List Core.Data.Order) : Json :=
  let order (o : Core.Data.Order) := Json.mkObj
    [("buyerOnlyReduces", o.buyerOnlyReduces), ("sellerOnlyReduces", o.sellerOnlyReduces),
     ("quantity", number o.qty), ("price", number o.price)]
  call name "trade" [("orders", Json.arr (orders.map order).toArray)] (Core.Data.trade orders)
    (Core.Accounts.trade orders.length)

private def matcherCall (name : String) (orders : List Core.Data.MatcherOrder) : Json :=
  let order (o : Core.Data.MatcherOrder) := Json.mkObj
    [("onlyReduces", o.onlyReduces), ("takerBuys", o.takerBuys), ("quantity", number o.qty),
     ("limit", number o.limit)]
  call name "tradeWithMatcher" [("orders", Json.arr (orders.map order).toArray)] (Core.Data.tradeWithMatcher orders)
    (Core.Accounts.tradeWithMatcher orders.length)

private def adapterInit (a : OracleAdapter.Data.Init) : Json :=
  call "adapterInit" "adapterInit"
    [("hasQuote", toString a.hasQuote.toNat), ("feedType", toString a.feedType.toNat),
     ("quoteFeedType", toString a.quoteFeedType.toNat), ("maxFeedAge", number a.maxFeedAge),
     ("maxConfBps", number a.maxConfBps), ("feedId", key a.feedId), ("quoteFeedId", key a.quoteFeedId),
     ("hybrid", toString a.hybrid.toNat), ("alphaBps", number a.alphaBps), ("maxDevBps", number a.maxDevBps)]
    (OracleAdapter.Data.init a) (OracleAdapter.Accounts.init (a.hasQuote != 0))

private def record (name : String) (quote : Bool) : Json :=
  call name "adapterRecord" [("format", toString PerpUpG0004.OracleAdapter.FEED_PYTH_V2.toNat), ("quote", quote)]
    (OracleAdapter.Data.record PerpUpG0004.OracleAdapter.FEED_PYTH_V2 quote) OracleAdapter.Accounts.record

private def unit : UInt64 := PerpUpG0004.Core.POS_SCALE

private def order (quantity : UInt64) : Core.Data.Order := ⟨false, false, quantity, 0⟩

/-- The price of the second market after `n` steps down, each the largest one its terms allow. -/
private def step : Nat → UInt64
  | 0 => 100 * unit
  | n + 1 => step n - step n / 40

private def calls (keys : String → Pubkey) : List Json :=
  let reward := keys "reward"
  let first : Terms :=
    { imBps := 3334, mmBps := 1667, liqFeeBps := 50, tradeFeeBps := 10, maxMoveBps := 75, maxOi := 1000 * unit,
      maxStaleness := 9000, minMm := 10000, fundingCfg := ((100 : UInt64) <<< 32) ||| ((9000 : UInt64) <<< 48), maxFrontBps := 100,
      rewardRecipient := reward, insuranceAuth := keys "insurance", bufferAuth := keys "buffer",
      rentTo := keys "rent" }
  let second : Terms :=
    { first with
      imBps := 2500, mmBps := 1500, liqFeeBps := 100, tradeFeeBps := 20, maxMoveBps := 250, fundingCfg := 0,
      maxFrontBps := 0, insuranceAuth := Pubkey.zero, bufferAuth := Pubkey.zero }
  let adapter : OracleAdapter.Data.Init :=
    { hasQuote := 1, feedType := PerpUpG0004.OracleAdapter.FEED_PYTH_V2,
      quoteFeedType := PerpUpG0004.OracleAdapter.FEED_PYTH_V2, maxFeedAge := 60, maxConfBps := 500,
      feedId := keys "baseFeed", quoteFeedId := keys "quoteFeed", hybrid := 1, alphaBps := 2000, maxDevBps := 300 }
  let price (n : Nat) :=
    amountCall s!"price{n}" "updateOracle" Percolator.IxOp.updateOracle (step n) Core.Accounts.updateOracle
  let deposit (name : String) (v : UInt64) :=
    amountCall name "depositCollateral" Percolator.IxOp.depositCollateral v Core.Accounts.deposit
  let pot (name : String) (op : UInt8) (v : UInt64) (accounts : List PerpUpG0004.Meta) :=
    amountCall name name op v accounts
  [call "initDex" "initDex" [("allowFreeze", "1")] (Core.Data.initDex 1) Core.Accounts.initDex,
   marketCall "createFirstMarket" first,
   marketCall "createSecondMarket" second,
   adapterInit adapter,
   record "recordBase" false,
   record "recordQuote" true,
   call "crank" "adapterCrank" [] OracleAdapter.Data.crank OracleAdapter.Accounts.crank,
   price 0, price 1, price 2, price 3, price 4, price 5, price 6, price 7, price 8, price 9, price 10, price 11,
   price 12,
   bareCall "initPortfolio" "initPortfolio" Percolator.IxOp.initPortfolio Core.Accounts.initPortfolio,
   deposit "depositLarge" (1000 * unit),
   deposit "depositSmall" (130 * unit),
   tradeCall "openFirst" [order unit],
   tradeCall "openSecond" [order 0, order (5 * unit)],
   -- A part closed again at a named price, with both sides saying that they only reduce.
   tradeCall "closeSome" [⟨true, true, unit / 4, 123556789⟩, order 0],
   matcherCall "matcherFill" [⟨false, true, unit / 2, 200 * unit⟩],
   pot "depositInsurance" Percolator.IxOp.depositInsurance 1234567 Core.Accounts.deposit,
   pot "depositBuffer" Percolator.IxOp.depositBuffer 2345678 Core.Accounts.deposit,
   pot "withdrawInsurance" Percolator.IxOp.withdrawInsurance 1000 Core.Accounts.potPayout,
   pot "withdrawBuffer" Percolator.IxOp.withdrawBuffer 2000 Core.Accounts.potPayout,
   pot "claimReward" Percolator.IxOp.claimReward 0 Core.Accounts.potPayout,
   amountCall "withdrawCollateral" "withdrawCollateral" Percolator.IxOp.withdrawCollateral unit
     (Core.Accounts.withdrawCollateral 1),
   bareCall "refresh" "refreshPortfolio" Percolator.IxOp.refreshLeg (Core.Accounts.walk 1),
   bareCall "setMatcher" "setMatcher" Percolator.IxOp.setPortfolioMatcher Core.Accounts.setMatcher,
   call "takeover" "takeover" [("quantities", Json.arr #[number 0xFFFFFFFFFFFFFFFF])]
     (Core.Data.takeover [0xFFFFFFFFFFFFFFFF]) (Core.Accounts.takeover 1),
   bareCall "liquidate" "liquidate" Percolator.IxOp.liquidate (Core.Accounts.walk 1),
   bareCall "startWindDown" "startWindDown" Percolator.IxOp.startWindDown Core.Accounts.startWindDown,
   bareCall "clearPosition" "clearPosition" Percolator.IxOp.clearDeadLeg Core.Accounts.clearPosition,
   bareCall "resolve" "resolveMarket" Percolator.IxOp.resolveMarket Core.Accounts.resolve,
   call "claimResolved" "claimResolved" [("place", "1")] (Core.Data.claimResolved 1) Core.Accounts.claimResolved,
   bareCall "closePortfolio" "closePortfolio" Percolator.IxOp.closeAccount Core.Accounts.closePortfolio,
   bareCall "closeMarket" "closeMarket" Percolator.IxOp.closeMarket Core.Accounts.closeMarket]

private def parseKey (text : String) : Option Pubkey := do
  let digit (c : Char) : Option Nat := "0123456789abcdef".toList.idxOf? c
  let rec pairs : List Char → Option (List UInt8)
    | [] => some []
    | a :: b :: rest => do return UInt8.ofNat ((← digit a) * 16 + (← digit b)) :: (← pairs rest)
    | [_] => none
  let bytes ← pairs text.toList
  guard (bytes.length == 32)
  let word (i : Nat) := ((bytes.drop (8 * i)).take 8).foldr (fun (b : UInt8) (w : UInt64) => w <<< 8 ||| b.toUInt64) 0
  return ⟨word 0, word 1, word 2, word 3⟩

private def emit : IO Unit := do
  let some path ← IO.getEnv "PERPUP_KEYS" | throw (IO.userError "PERPUP_KEYS names no file")
  let file ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let read (name : String) : IO Pubkey := do
    let text ← IO.ofExcept (file.getObjValAs? String name)
    let some parsed := parseKey text | throw (IO.userError s!"{name} is no key")
    return parsed
  let names := ["reward", "insurance", "buffer", "rent", "baseFeed", "quoteFeed"]
  let keys ← names.mapM fun name => return (name, ← read name)
  let of (name : String) := (keys.lookup name).getD Pubkey.zero
  IO.println (Json.mkObj
    [("layouts", layouts), ("constants", constants), ("calls", Json.arr (calls of).toArray)]).pretty

#eval emit
