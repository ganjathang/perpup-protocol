-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import PerpUpG0004.Bytes
import PerpUpG0004.OracleAdapter
import PerpUpG0004.EmitTables
import Percolator.Oracles.Audit.AdapterCrank
import Percolator.Oracles.Audit.AdapterInit
import Percolator.Oracles.Audit.AdapterRecord

/-!
Upstream's decoders of the adapter's instruction data read from our bytes what we put in, for every value.
-/
set_option autoImplicit false

namespace PerpUpG0004.OracleAdapter.Data
open LeanSVM LeanSVM.Verify Percolator.Oracles.Audit PerpUpG0004.Bytes PerpUpG0004.OracleAdapter

theorem authoritySeeds_upstream (adapter : Pubkey) : authoritySeeds adapter = AdapterInit.seeds adapter := rfl

theorem init_size (a : Init) : (init a).length = 101 := by
  simp [init, u64ToLeBytes, pubkeyToBytes]

theorem init_read (a : Init) : AdapterInit.argsOf (data (init a)) =
    ⟨a.hasQuote, a.feedType, a.quoteFeedType, a.maxFeedAge, a.maxConfBps, a.feedId, a.quoteFeedId, a.hybrid,
      a.alphaBps, a.maxDevBps⟩ := by
  have number : ∀ (pre post : List UInt8) (v : UInt64) (n : Nat), pre.length = n →
      init a = pre ++ (u64ToLeBytes v ++ post) → byteArrayReadU64 (data (init a)) n = v := by
    intro pre post v n len same
    rw [same, readU64_at pre post v n len]
  have key : ∀ (pre post : List UInt8) (k : Pubkey) (n : Nat), pre.length = n →
      init a = pre ++ (pubkeyToBytes k ++ post) → byteArrayReadPubkey (data (init a)) n = k := by
    intro pre post k n len same
    rw [same, readPubkey_at pre post k n len]
  let head := [OP_INIT, a.hasQuote, a.feedType, a.quoteFeedType]
  let age := u64ToLeBytes a.maxFeedAge
  let conf := u64ToLeBytes a.maxConfBps
  let id := pubkeyToBytes a.feedId
  let quoteId := pubkeyToBytes a.quoteFeedId
  let alpha := u64ToLeBytes a.alphaBps
  let dev := u64ToLeBytes a.maxDevBps
  have h4 := number head (conf ++ id ++ quoteId ++ [a.hybrid] ++ alpha ++ dev) a.maxFeedAge 4 rfl rfl
  have h12 := number (head ++ age) (id ++ quoteId ++ [a.hybrid] ++ alpha ++ dev) a.maxConfBps 12 rfl rfl
  have h20 := key (head ++ age ++ conf) (quoteId ++ [a.hybrid] ++ alpha ++ dev) a.feedId 20 rfl rfl
  have h52 := key (head ++ age ++ conf ++ id) ([a.hybrid] ++ alpha ++ dev) a.quoteFeedId 52 rfl rfl
  have h85 := number (head ++ age ++ conf ++ id ++ quoteId ++ [a.hybrid]) dev a.alphaBps 85 rfl rfl
  have h93 := number (head ++ age ++ conf ++ id ++ quoteId ++ [a.hybrid] ++ alpha) [] a.maxDevBps 93 rfl rfl
  have h1 : byteArrayRead (data (init a)) 1 = a.hasQuote := by rw [Bytes.read]; rfl
  have h2 : byteArrayRead (data (init a)) 2 = a.feedType := by rw [Bytes.read]; rfl
  have h3 : byteArrayRead (data (init a)) 3 = a.quoteFeedType := by rw [Bytes.read]; rfl
  have h84 : byteArrayRead (data (init a)) 84 = a.hybrid := by rw [Bytes.read]; rfl
  simp [AdapterInit.argsOf, h1, h2, h3, h4, h12, h20, h52, h84, h85, h93]

theorem record_read (d : AdapterRecord.Record) (format : UInt8) (quote : Bool)
    (h : d.ix = data (record format quote)) : d.kind = format + if quote then 4 else 0 := by
  simp [AdapterRecord.Record.kind, h, record, Bytes.read]

end PerpUpG0004.OracleAdapter.Data

/-! The account names of each call are those of upstream's account tables. -/
namespace PerpUpG0004.OracleAdapter.Accounts

private abbrev names (accounts : List PerpUpG0004.Meta) := accounts.map (·.name)

theorem init_names : names (init false) = upstreamAccounts% Percolator.Oracles.Audit.AdapterInit.InitAcc := rfl
theorem record_names : names record = upstreamAccounts% Percolator.Oracles.Audit.AdapterRecord.RecordAccounts := rfl
theorem crank_names : names crank = upstreamAccounts% Percolator.Oracles.Audit.AdapterCrank.CrankAccounts := rfl

end PerpUpG0004.OracleAdapter.Accounts
