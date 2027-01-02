/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The premises of `MarketClosing` hold together. A call of Core with the terms of a reservation is accepted (`made_ok`), three calls
  close the market that it made (`closing_met`), and with one atom in the buffer or in the insurance the same three calls exist, but
  the last one is refused (`funded_met`).
-/
import PerpUpG0004.MarketClosing
import Percolator.Core.Proofs.CreateMarketExample

set_option autoImplicit false

namespace PerpUpG0004.MarketClosingChecks

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0004.Wrapper PerpUpG0004.MarketClosing
open Percolator
open Percolator.Core.Abi (abiWMktKey abiWOwnerKey abiWMintKey abiDexKey abiMintAcct)
open PerpUpG0004.LpPoolBlock (coreProgram)
open PerpUpG0004.GraduationMoney (rows still)
open PerpUpG0004.GraduationProofs (word)
open PerpUpG0004.LpAccounts (role nameOf)
open Percolator.Core.Audit Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Cranks Percolator.Core.Audit.Resolve
open Percolator.Core.Proofs.CreateMarket (exampleDex exampleMarket dataOf)

/-! ### The market of a reservation -/

def reward : Pubkey := ⟨21, 0, 0, 0⟩
def pool : Pubkey := ⟨22, 0, 0, 0⟩

/-- Core's op 2 with the terms `t`, under Core's own id. The dex gives the number 7, and the slot is 1. -/
def makes (t : Percolator.Core.Impl.CreateMarket.Terms) : CreateMarket.Call where
  c := WitnessAuto.mkChain 1 [{ exampleDex with owner := coreProgram }, { exampleMarket with owner := coreProgram }, abiMintAcct]
  pid := coreProgram
  sg := [abiWMktKey]
  ix := dataOf t
  metas := [⟨abiDexKey, true⟩, ⟨abiWMktKey, true⟩, ⟨abiWMintKey, false⟩, ⟨abiWOwnerKey, false⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := by decide
  fits := ⟨by decide, by decide +kernel, by
    have size : (dataOf t).size = 209 := rfl
    rw [size]
    decide +kernel⟩
  opcode := ⟨by
    change 0 < 209
    decide, rfl⟩
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

/-- The same with the terms of a reservation, at the highest trading fee. -/
def made : CreateMarket.Call := makes (asked 750 Policy.MARKET_TRADE_FEE_MAX_BPS 3 reward pool abiWOwnerKey)

theorem made_terms : made.terms = asked 750 Policy.MARKET_TRADE_FEE_MAX_BPS 3 reward pool abiWOwnerKey := by
  refine (Percolator.Core.Impl.CreateMarket.Terms.mk.injEq ..).mpr ?_
  repeat' apply And.intro
  all_goals decide +kernel

theorem made_ok : made.ok := by
  refine (Percolator.Core.Proofs.CreateMarket.works _).mpr
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  case refine_2 =>
    unfold Attempt.Distinct
    decide +kernel
  case refine_4 => exact show metaIsWritable made.metas _ = true by decide +kernel
  case refine_5 => exact show metaIsWritable made.metas abiWMktKey = true by decide +kernel
  case refine_6 => exact List.mem_singleton.mpr rfl
  all_goals decide +kernel

/-- For any memory there is data with its bytes, so `Handed` can hold. -/
theorem handed_met (x : SvmState) (p : UInt64) (n : Nat) : ∃ ix, Handed ix x p n := by
  refine ⟨⟨Array.ofFn fun i : Fin n => x.mem (p + UInt64.ofNat i)⟩, Array.size_ofFn, fun i l => ?_⟩
  have h : i < (⟨Array.ofFn fun i : Fin n => x.mem (p + UInt64.ofNat i)⟩ : ByteArray).size :=
    Nat.lt_of_lt_of_eq l Array.size_ofFn.symm
  unfold byteArrayRead
  rw [dite_eq_left h]
  exact Array.getElem_ofFn _

/-- The ten accounts of a reservation with the keys of `made`: 0 the payer, 1 the market, 2 the dex, 3 the mint, 4 the price key,
    which is the payer here, and 8 Core. -/
def names : List (UInt64 × UInt64) :=
  rows 10 ++ ([(0, abiWOwnerKey), (1, abiWMktKey), (2, abiDexKey), (3, abiWMintKey), (4, abiWOwnerKey), (8, coreProgram)] :
    List (UInt64 × Pubkey)).flatMap fun (i, k) => let p := 0x400000008 + 0x10000 * i
      [(p, k.w0), (p + 8, k.w1), (p + 16, k.w2), (p + 24, k.w3)]

/-- **`Called` can hold** for the call `made`, which Core accepts, with Core as account 8 and its payer as account 0. The two states
    are made for this and are not those of a run. -/
theorem called_met (base : SvmState) : ∃ (s x : SvmState) (arr buf : UInt64), Called made s x arr buf ∧
    nameOf s arr 8 = coreProgram ∧ nameOf s arr 0 = abiWOwnerKey := by
  have key (i : UInt64) (k : Pubkey) (at_ : (still base names).readU64 (0x300000000 + 8 * i) = 0x400000000 + 0x10000 * i)
      (h : readPubkey (still base names) (0x400000000 + 0x10000 * i + 8) = k) : nameOf (still base names) 0x300000000 i = k := by
    unfold nameOf role
    rw [at_, h]
  have four {p : UInt64} {k : Pubkey} (a : (still base names).readU64 p = k.w0) (b : (still base names).readU64 (p + 8) = k.w1)
      (c : (still base names).readU64 (p + 16) = k.w2) (d : (still base names).readU64 (p + 24) = k.w3) :
      readPubkey (still base names) p = k := by
    unfold readPubkey
    rw [a, b, c, d]
  have k0 := key 0 abiWOwnerKey (word (by decide))
    (four (word (by decide)) (word (by decide)) (word (by decide)) (word (by decide)))
  have k1 := key 1 abiWMktKey (word (by decide))
    (four (word (by decide)) (word (by decide)) (word (by decide)) (word (by decide)))
  have k2 := key 2 abiDexKey (word (by decide))
    (four (word (by decide)) (word (by decide)) (word (by decide)) (word (by decide)))
  have k3 := key 3 abiWMintKey (word (by decide))
    (four (word (by decide)) (word (by decide)) (word (by decide)) (word (by decide)))
  have k4 := key 4 abiWOwnerKey (word (by decide))
    (four (word (by decide)) (word (by decide)) (word (by decide)) (word (by decide)))
  have k8 := key 8 coreProgram (word (by decide))
    (four (word (by decide)) (word (by decide)) (word (by decide)) (word (by decide)))
  refine ⟨still base names, { base with mem := fun a => byteArrayRead made.ix a.toNat }, 0x300000000, 0 - 328,
    ⟨k8.symm, k2.symm, k1.symm, k3.symm, k4.symm, rfl, fun i l => ?_⟩, k8, k0⟩
  generalize made.ix = ix
  have e : (0 - 328 + 328 + UInt64.ofNat i : UInt64).toNat = i := by
    rw [show (0 - 328 + 328 : UInt64) = 0 by decide, UInt64.zero_add, UInt64.toNat_ofNat']
    omega
  exact (congrArg (byteArrayRead ix) e).symm

/-! ### Three calls for any stored market -/

/-- The payer, and the account `old` at the address of the market. -/
def chain (slot : UInt64) (old : ChainAcct) : Chain where
  slot := slot
  accts := fun k => if k = abiWMktKey then some { old with key := abiWMktKey } else
    if k = abiWOwnerKey then some ⟨abiWOwnerKey, systemProgId, 5, ByteArray.empty, false⟩ else none
  keysConsistent := fun k a found => by
    split at found
    · next h => cases found; exact h.symm
    · split at found
      · next h => cases found; exact h.symm
      · cases found

/-- An account of the size of a market at the market's address. -/
def Stored (old : ChainAcct) : Prop := old.key = abiWMktKey ∧ old.data.size = Rec.Market.size.toNat

theorem small {old : ChainAcct} (s : Stored old) (slot : UInt64) (k : Pubkey) :
    ((chain slot old).acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH := by
  unfold Chain.acctOrEmpty chain
  dsimp only
  split
  · next a found =>
    split at found
    · cases found; exact Nat.le_trans (Nat.le_of_eq s.2) (by decide)
    · split at found
      · cases found; exact Nat.zero_le _
      · cases found
  · exact Nat.zero_le _

def one (op : UInt8) : ByteArray := ByteArray.mk #[op]

theorem fits (slot : UInt64) {old : ChainAcct} (s : Stored old) (metas : List TxAccMeta) (op : UInt8) (few : metas.length ≤ 2)
    (once : (metas.map TxAccMeta.key).Nodup) : AgaveTxBounds (chain slot old) metas [] (one op) :=
  ConstructiveChainAuto.LocalTxSetup.bounds (progId := coreProgram)
    ⟨fun m _ => small s slot m.key, Nat.le_trans few (by decide), show 1 ≤ PACKET_DATA_SIZE by decide, once⟩

def downOf (slot : UInt64) {old : ChainAcct} (s : Stored old) : WindDown where
  c := chain slot old
  pid := coreProgram
  sg := []
  ix := one IxOp.startWindDown
  metas := [⟨abiWMktKey, true⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := by decide
  fits := fits slot s _ _ (by decide) (by decide +kernel)
  opcode := by decide
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

def overOf (slot : UInt64) {old : ChainAcct} (s : Stored old) : ResolveCall where
  c := chain slot old
  pid := coreProgram
  sg := []
  ix := one IxOp.resolveMarket
  metas := [⟨abiWMktKey, true⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := by decide
  fits := fits slot s _ _ (by decide) (by decide +kernel)
  opcode := by decide
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

def closeOf (slot : UInt64) {old : ChainAcct} (s : Stored old) : CloseMkt where
  c := chain slot old
  pid := coreProgram
  sg := []
  ix := one IxOp.closeMarket
  metas := [⟨abiWMktKey, true⟩, ⟨abiWOwnerKey, true⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := by decide
  fits := fits slot s _ _ (by decide) (by decide +kernel)
  opcode := by decide
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem found (slot : UInt64) {old : ChainAcct} (s : Stored old) : (chain slot old).acctOrEmpty abiWMktKey = old := by
  have k := s.1
  cases old
  cases k
  rfl

/-- A call that only changes the data of the market, or is refused, leaves it where it is, with its lamports. -/
theorem still {R : Type} {a : AttemptAccount R} {ok : Prop} (yes : ok → a.OnlyDataChanges) (no : ¬ok → a.new = a.old)
    (s : Stored a.old) : Stored a.new ∧ a.new.lamports = a.old.lamports := by
  by_cases h : ok
  · have o := yes h
    exact ⟨⟨by rw [o.2.1]; exact s.1, o.2.2.trans s.2⟩, by rw [o.2.1]⟩
  · rw [no h]; exact ⟨s, rfl⟩

/-- For every account of a market's size at that address there are three calls as `Ending` asks, the first in any given slot. -/
theorem ending_met {old : ChainAcct} (s : Stored old) (slot : UInt64) (paid : Fits (5 + old.lamports.toNat)) :
    ∃ down over close, down.c.slot = slot ∧ Ending old coreProgram abiWOwnerKey down over close := by
  have e1 : (downOf slot s).mkt.old = old := found slot s
  obtain ⟨s1, l1⟩ := still (fun ok => (windDown_effect (downOf slot s) ok).2.1)
    (fun no => congrArg (fun c : Chain => c.acctOrEmpty abiWMktKey) ((downOf slot s).refused no)) (e1.symm ▸ s)
  have e2 : (overOf slot s1).mkt.old = (downOf slot s).mkt.new := found slot s1
  obtain ⟨s2, l2⟩ := still (fun ok => (resolve_effect (overOf slot s1) ok).2.1)
    (fun no => congrArg (fun c : Chain => c.acctOrEmpty abiWMktKey) ((overOf slot s1).refused no)) (e2.symm ▸ s1)
  refine ⟨downOf slot s, overOf slot s1, closeOf slot s2, rfl, ⟨rfl, rfl, ?_, rfl, e1⟩, ⟨rfl, rfl, ?_, rfl, e2⟩,
    ⟨rfl, ?_, rfl, ?_, ?_, rfl, found slot s2⟩, rfl, paid⟩
  · exact show metaIsWritable [⟨abiWMktKey, true⟩] abiWMktKey = true by decide +kernel
  · exact show metaIsWritable [⟨abiWMktKey, true⟩] abiWMktKey = true by decide +kernel
  · unfold Attempt.Distinct
    exact show List.Nodup [abiWMktKey, abiWOwnerKey] by decide +kernel
  · exact show metaIsWritable [⟨abiWMktKey, true⟩, ⟨abiWOwnerKey, true⟩] abiWMktKey = true by decide +kernel
  · exact show metaIsWritable [⟨abiWMktKey, true⟩, ⟨abiWOwnerKey, true⟩] abiWOwnerKey = true by decide +kernel

/-! ### Both ends -/

/-- The market of `made` is closed by three calls after the staleness bound. -/
theorem closing_met : ∃ down over close, Ending made.market.new made.pid abiWOwnerKey down over close ∧
    made.c.slot.toNat + Policy.MARKET_MAX_STALENESS_SLOTS.toNat < down.c.slot.toNat ∧ down.ok ∧ over.ok ∧ close.ok ∧
      close.mkt.Closed := by
  have h := Percolator.Core.Proofs.CreateMarket.exactlyAsAsked made made_ok
  have was : made.market.old = { exampleMarket with owner := coreProgram } := rfl
  have s : Stored made.market.new := ⟨by rw [h.1.2.1, was]; rfl, h.2.1.2.2.1⟩
  have l : made.market.new.lamports = 1 := by rw [h.1.2.1, was]; rfl
  obtain ⟨down, over, close, slot, e⟩ := ending_met s 9_002 (by rw [l]; unfold Fits; decide)
  have late : made.c.slot.toNat + Policy.MARKET_MAX_STALENESS_SLOTS.toNat < down.c.slot.toNat := by rw [slot]; decide +kernel
  obtain ⟨a, b, c, shut, -⟩ := reservation_closes made_ok made_terms e late
  exact ⟨down, over, close, e, late, a, b, c, shut⟩

/-- The market of `made` with one field written, by the words that Core writes for it. -/
def funded (pot : Rec.Market.Put) : ChainAcct :=
  { made.market.new with data := DslLifecycle.applyWordsBytes made.market.new.data (Rec.Market.set [pot]).words }

/-- What one atom in a pot leaves of a market that was just made: everything but that pot. For any market `m`, so that nothing of
    `made` is evaluated here. -/
theorem with_atom {m : Rec.Market} {t : Percolator.Core.Impl.CreateMarket.Terms} {slot : UInt64} (is : Made m t slot) {pot : Rec.Market.Put}
    (h : pot = .buffer 1 ∨ pot = .insurance 1) :
    Unused (Rec.Market.Put.apply pot m) ∧ (Rec.Market.Put.apply pot m).status = STATUS_ACTIVE ∧
      (Rec.Market.Put.apply pot m).lastOracleSlot = slot ∧ (Rec.Market.Put.apply pot m).maxStaleness = t.maxStaleness ∧
      (Rec.Market.Put.apply pot m).rentTo = t.rentTo ∧
      Fits ((Rec.Market.Put.apply pot m).insurance.toNat + (Rec.Market.Put.apply pot m).buffer.toNat) ∧
      ¬((Rec.Market.Put.apply pot m).insurance = 0 ∧ (Rec.Market.Put.apply pot m).buffer = 0) := by
  have u := is.unused
  have i := is.insurance; have b := is.buffer
  rcases h with rfl | rfl
  · refine ⟨⟨u.long, u.short, u.unitsLong, u.unitsShort, u.legs, u.gains, u.pool, u.rewards⟩, is.status, is.since, is.bound, is.rent, ?_,
      fun q => absurd (show (1 : UInt64) = 0 from q.2) (by decide)⟩
    show Fits (m.insurance.toNat + (1 : UInt64).toNat)
    rw [i]; unfold Fits; decide
  · refine ⟨⟨u.long, u.short, u.unitsLong, u.unitsShort, u.legs, u.gains, u.pool, u.rewards⟩, is.status, is.since, is.bound, is.rent, ?_,
      fun q => absurd (show (1 : UInt64) = 0 from q.1) (by decide)⟩
    show Fits ((1 : UInt64).toNat + m.buffer.toNat)
    rw [b]; unfold Fits; decide

/-- **One atom from a stranger is enough.** The market of `made` with one atom in the buffer or in the insurance, and nothing else
    changed: the first two calls are accepted and the close is refused. How the atom got there is not part of this; Core's proofs of
    its deposits say that they change just this field, and the harness makes both deposits. -/
theorem funded_met {pot : Rec.Market.Put} (h : pot = .buffer 1 ∨ pot = .insurance 1) : ∃ down over close,
    Ending (funded pot) coreProgram abiWOwnerKey down over close ∧ down.ok ∧ over.ok ∧ ¬close.ok := by
  have made_ := Percolator.Core.Proofs.CreateMarket.exactlyAsAsked made made_ok
  have was : made.market.old = { exampleMarket with owner := coreProgram } := rfl
  have fit : Rec.Market.size.toNat ≤ made.market.new.data.size := Nat.le_of_eq made_.2.1.2.2.1.symm
  have l : made.market.new.lamports = 1 := by rw [made_.1.2.1, was]; rfl
  have m : Made (Rec.Market.readBytes made.market.new.data) made.terms made.c.slot := created made_ok
  have now : Rec.Market.readBytes (funded pot).data = Rec.Market.Put.apply pot (Rec.Market.readBytes made.market.new.data) :=
    Rec.Market.readBytes_set _ [pot] fit
  have at_ : MarketAt (funded pot) coreProgram := by
    obtain ⟨a, b, c, tag⟩ := made_.2.1
    exact ⟨a, b, (DslLifecycle.applyWordsBytes_size _ _).trans c, Rec.Market.set_marker _ [pot] fit tag⟩
  have s : Stored (funded pot) := ⟨by show made.market.new.key = _; rw [made_.1.2.1, was]; rfl, at_.2.2.1⟩
  obtain ⟨down, over, close, slot, e⟩ := ending_met s 9_002 (show Fits (5 + made.market.new.lamports.toNat) by
    rw [l]; unfold Fits; decide)
  obtain ⟨unused, active, since, bound, rent, fits, kept⟩ := with_atom m h
  rw [← now] at unused active since bound rent fits kept
  have slot1 : made.c.slot = 1 := rfl
  have stale : made.terms.maxStaleness = Policy.MARKET_MAX_STALENESS_SLOTS := by rw [made_terms]; rfl
  have payer : made.terms.rentTo = abiWOwnerKey := by rw [made_terms]; rfl
  obtain ⟨a, b, c, -⟩ := closes_iff_empty e at_ unused active (by rw [since, bound, slot, slot1, stale]; decide) (rent.trans payer) fits
  exact ⟨down, over, close, e, a, b, fun ok => kept (c.mp ok)⟩

end PerpUpG0004.MarketClosingChecks
