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
open Percolator.Core.Abi (abiWMktKey abiWOwnerKey abiVaultPid)
open Percolator.Core.Audit Percolator.Core.Audit.OwnerOps Percolator.Core.Audit.Cranks Percolator.Core.Audit.Resolve
open Percolator.Core.Proofs.CreateMarket (exampleOf)

/-! ### The market of a reservation -/

def reward : Pubkey := ⟨21, 0, 0, 0⟩
def pool : Pubkey := ⟨22, 0, 0, 0⟩

/-- Core's op 2 with the terms of a reservation. The dex gives the number 7, and the slot is 1. -/
def made : CreateMarket.Call := exampleOf (asked 750 reward pool abiWOwnerKey)

theorem made_terms : made.terms = asked 750 reward pool abiWOwnerKey := by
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
  ConstructiveChainAuto.LocalTxSetup.bounds (progId := abiVaultPid)
    ⟨fun m _ => small s slot m.key, Nat.le_trans few (by decide), show 1 ≤ PACKET_DATA_SIZE by decide, once⟩

def downOf (slot : UInt64) {old : ChainAcct} (s : Stored old) : WindDown where
  c := chain slot old
  pid := abiVaultPid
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
  pid := abiVaultPid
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
  pid := abiVaultPid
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
    ∃ down over close, down.c.slot = slot ∧ Ending old abiVaultPid abiWOwnerKey down over close := by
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
  have was : made.market.old = Percolator.Core.Proofs.CreateMarket.exampleMarket := rfl
  have s : Stored made.market.new := ⟨by rw [h.1.2.1, was]; rfl, h.2.1.2.2.1⟩
  have l : made.market.new.lamports = 1 := by rw [h.1.2.1, was]; rfl
  obtain ⟨down, over, close, slot, e⟩ := ending_met s 9_002 (by rw [l]; unfold Fits; decide)
  have late : made.c.slot.toNat + Policy.MARKET_MAX_STALENESS_SLOTS.toNat < down.c.slot.toNat := by rw [slot]; decide +kernel
  obtain ⟨a, b, c, shut, -⟩ := reservation_closes made_ok made_terms e late
  exact ⟨down, over, close, e, late, a, b, c, shut⟩

/-- A market with the terms of `made` in which nobody has traded, with one atom at byte `pot`. -/
def funded (pot : Nat) : ChainAcct :=
  ⟨abiWMktKey, abiVaultPid, 1, ⟨⟨(List.range Rec.Market.size.toNat).map fun i =>
    (([(0, 0x4D), (1, 0x4B), (2, 0x54), (3, 0x50), (4, STATUS_ACTIVE), (80, 21), (144, 22), (176, 7), (184, 7), (192, 7), (200, 7),
      (264, 0x28), (265, 0x23), (288, 1), (pot, 1)] : List (Nat × UInt8)).lookup i).getD 0⟩⟩, false⟩

/-- **One atom from a stranger is enough.** With one atom in the buffer (byte 392) or in the insurance (byte 368) the first two
    calls are accepted and the close is refused. -/
theorem funded_met {pot : Nat} (h : pot = 392 ∨ pot = 368) : ∃ down over close,
    Ending (funded pot) abiVaultPid abiWOwnerKey down over close ∧ down.ok ∧ over.ok ∧ ¬close.ok := by
  have s : Stored (funded pot) := ⟨rfl, by rcases h with rfl | rfl <;> decide +kernel⟩
  obtain ⟨down, over, close, slot, e⟩ := ending_met s 9_002 (show 5 + 1 < 2 ^ 64 by decide)
  obtain ⟨a, b, c, -⟩ := closes_iff_empty e
    (by unfold MarketAt IsRecord; rcases h with rfl | rfl <;> decide +kernel)
    (by rcases h with rfl | rfl <;> (constructor <;> decide +kernel))
    (by rcases h with rfl | rfl <;> decide +kernel) (by rw [slot]; rcases h with rfl | rfl <;> decide +kernel)
    (by rcases h with rfl | rfl <;> decide +kernel) (by unfold Fits; rcases h with rfl | rfl <;> decide +kernel)
  refine ⟨down, over, close, e, a, b, fun ok => absurd (c.mp ok) ?_⟩
  rcases h with rfl | rfl <;> decide +kernel

end PerpUpG0004.MarketClosingChecks
