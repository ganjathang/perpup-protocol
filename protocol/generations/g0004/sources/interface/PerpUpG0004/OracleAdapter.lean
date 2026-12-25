-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import Percolator.Oracle.Impl.Formats
import Percolator.Oracle.Records
import PerpUpG0004.Meta

/-!
Every read of and call into the pinned OracleAdapter, and the price account it reads, which the price program writes.
-/
set_option autoImplicit false

namespace PerpUpG0004.OracleAdapter

export Percolator.OracleAdapter (MAGIC_ADAPTER TAG_ORAC_AUTH MAX_ORACLE_STALENESS FEED_CUSTOM FEED_PYTH_V2
  FEED_CHAINLINK FEED_SWITCHBOARD DISC_PYTH_V2 FLAG_HAS_QUOTE FLAG_PIN_FID FLAG_PIN_QFID FLAG_HYBRID_AH)

namespace OErr
export Percolator.OracleAdapter.OErr (feedStale feedWideConf feedMismatch progMismatch badFeedFormat badFeedId)
end OErr

namespace PythOff
export Percolator.OracleAdapter.PythOff (minSize verLevel feedId price conf expo publishTime postedSlot)
end PythOff

namespace Adapter
export Percolator.Oracle.Rec.Adapter (size marker pdaBumpOff feedTypeOff quoteFeedTypeOff flagsOff percProgOff
  marketOff feedAccountOff maxFeedAgeOff maxConfBpsOff feedOwnerOff feedIdOff quoteFeedOff quoteFeedOwnerOff
  quoteFeedIdOff ewmaAlphaBpsOff averageOff ewmaMaxDevBpsOff movedAtOff baseSeenOff baseLiveOff baseIdOff basePriceOff
  baseConfOff baseTimeOff baseLookedAtOff quoteSeenOff quoteLiveOff quoteIdOff quotePriceOff quoteConfOff quoteTimeOff
  quoteLookedAtOff dexOff marketIdOff)
end Adapter

open LeanSVM LeanSVM.Verify

/-- The seeds of the address that signs prices for a market. -/
def authoritySeeds (adapter : Pubkey) : List UInt8 := u32ToLeBytes TAG_ORAC_AUTH ++ pubkeyToBytes adapter

/-! ## Calls: the instruction data

Upstream writes the three operation numbers as literals in its dispatch. -/

namespace Data

def OP_INIT : UInt8 := 0
def OP_CRANK : UInt8 := 1
def OP_RECORD : UInt8 := 2

/-- What an Init asks. -/
structure Init where
  (hasQuote feedType quoteFeedType : UInt8)
  (maxFeedAge maxConfBps : UInt64)
  (feedId quoteFeedId : Pubkey)
  (hybrid : UInt8)
  (alphaBps maxDevBps : UInt64)

def init (a : Init) : List UInt8 :=
  [OP_INIT, a.hasQuote, a.feedType, a.quoteFeedType] ++ u64ToLeBytes a.maxFeedAge ++ u64ToLeBytes a.maxConfBps ++
    pubkeyToBytes a.feedId ++ pubkeyToBytes a.quoteFeedId ++ [a.hybrid] ++ u64ToLeBytes a.alphaBps ++
    u64ToLeBytes a.maxDevBps

def crank : List UInt8 := [OP_CRANK]

/-- `format` is one of the `FEED_` numbers. -/
def record (format : UInt8) (quote : Bool) : List UInt8 := [OP_RECORD, format + if quote then 4 else 0]

end Data

/-! ## Calls: the accounts, in order, by the names of upstream's account tables -/

namespace Accounts
open PerpUpG0004.Meta

/-- Upstream's table ends at the base feed; the quote feed follows when the adapter has one. -/
def init (hasQuote : Bool) :=
  [signWrite "adapter", read "authority", read "core", read "market", read "feed"] ++
    if hasQuote then [read "quoteFeed"] else []
def record := [write "adapter", read "feed"]
def crank := [read "adapter", write "market", read "authority", read "core"]

end Accounts
end PerpUpG0004.OracleAdapter
