/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The premises of LpWaiting.lean hold in a state of the compiled programs. The five accounts of Core below hold the bytes that the harness
  has in its test `a_redemption_with_a_position_pays_what_is_free_and_locks_the_rest_until_the_cohort_settles`, right after the settlement
  was refused: one trader is long, the pool is short, and all 11,111,285,924 shares are locked. `state_met` proves that it is
  a state as in `Waiting`, and `tested_shares_wait` applies the theorem to it. That these are the bytes of that run is copied, not proved.
  The `#guard` lines execute the compiled Lean of the Wrapper's settlement with the same figures: a test by evaluation, not a proof.
-/
import PerpUpG0004.LpWaiting
import PerpUpG0004.LpCohortChecks
import Percolator.Core.Proofs.PortfolioExamples

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.LpWaitingChecks

open LeanSVM LeanSVM.Verify PerpUpG0004.LpWaiting
open Percolator
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Proofs.PortfolioExamples (bytes bytes_size sum_only read_byte word_fast leg_fast)
open PerpUpG0004.LpCohortCalls (coreProgram)

/-! ### The accounts of the tested run -/

def dexKey : Pubkey := ⟨0x9d5d0ff1f77d681b, 0x4327ebc54176df14, 0x80db2ecdcf5ed54a, 0x5fe3268cff1feea1⟩
def mktKey : Pubkey := ⟨0x645cbf0593b06949, 0x9d4b272c37eaff5a, 0xc23eca965aa5e33f, 0x43d8f50662db9366⟩
def poolKey : Pubkey := ⟨0xb1d790624fe6feaa, 0x18e3e8616a8535, 0x52d1bff746e1c99, 0x1adea4fb101dbe0c⟩
def traderKey : Pubkey := ⟨0xf0e4229340743152, 0x790afa28e8f54a73, 0x791285de0c89b6a3, 0xf3bcea4f5919ced8⟩
def vaultKey : Pubkey := ⟨0xfc6504003cae82c, 0x1dc0c68f3e487d8, 0xed0e03b97b94062a, 0x800f7cc722d62eff⟩

def dexWords : List (Nat × UInt64) :=
  [(0, 0x106fe58454450), (8, 0x1baccfee688e2863), (16, 0x84565c77a9adde4d), (24, 0x3320ec72e326d065), (32, 0xc7802d68528937e0),
    (40, 0xfc6504003cae82c), (48, 0x1dc0c68f3e487d8), (56, 0xed0e03b97b94062a), (64, 0x800f7cc722d62eff), (72, 2)]
def mktWords : List (Nat × UInt64) :=
  [(0, 1347701581), (8, 1), (16, 0x9d5d0ff1f77d681b), (24, 0x4327ebc54176df14), (32, 0x80db2ecdcf5ed54a), (40, 0x5fe3268cff1feea1),
    (48, 0x940b748ccbc80801), (56, 0x19d28ac074682688), (64, 0xfc508fecfddb8d8a), (72, 0xbfdd3dd890cdb0d9), (80, 0xf0afa891bd241572),
    (88, 0x61f7598ab695c8ac), (96, 0x465121e4769c8187), (104, 0xa016865104f10248), (144, 0xe70dd1af182784fa), (152, 0x4e51d7bab2efe007),
    (160, 0x7a99750681d3d050), (168, 0x3e9b7c52020a3c58), (176, 0x5d490db77410c148), (184, 0x90dd515850e1f31c), (192, 0x23c8cab85bbbaa92),
    (200, 0xac20999c7769500c), (208, 3334), (216, 1667), (224, 50), (232, 10), (240, 75), (248, 400000000), (256, 10000), (264, 9000),
    (280, 50000000), (288, 1046), (296, 0x4000000000000000), (304, 0x400000746a528800), (312, 0x3fffff8b95ad7800), (320, 666666),
    (328, 666666), (336, 666666), (344, 666666), (352, 2), (392, 4000000), (440, 1008), (448, 0x4000000000000000)]
def poolWords : List (Nat × UInt64) :=
  [(0, 1330398800), (8, 0x9d5d0ff1f77d681b), (16, 0x4327ebc54176df14), (24, 0x80db2ecdcf5ed54a), (32, 0x5fe3268cff1feea1),
    (40, 0xe70dd1af182784fa), (48, 0x4e51d7bab2efe007), (56, 0x7a99750681d3d050), (64, 0x3e9b7c52020a3c58), (72, 0x6955b639483b5797),
    (80, 0x8390093307bd3716), (88, 0x93d4b7281cb2d43d), (96, 0xb9dc386393003520), (104, 50009954), (112, 5556662), (120, 5556662),
    (128, 11113323), (136, 513), (144, 1), (152, 0x645cbf0593b06949), (160, 0x9d4b272c37eaff5a), (168, 0xc23eca965aa5e33f),
    (176, 0x43d8f50662db9366), (184, 666666), (192, 0x3fffff8b95ad7800), (208, 5556662), (216, 11113323), (224, 5556662)]
def traderWords : List (Nat × UInt64) :=
  [(0, 1330398800), (8, 0x9d5d0ff1f77d681b), (16, 0x4327ebc54176df14), (24, 0x80db2ecdcf5ed54a), (32, 0x5fe3268cff1feea1),
    (40, 0xb08246e00ac4e1fe), (48, 0x8ea32b4e710fdb45), (56, 0xaeac8ad1f41d90e1), (64, 0x95602603513c27a5), (104, 994338337), (112, 5556662),
    (120, 5556662), (128, 11113323), (136, 257), (144, 1), (152, 0x645cbf0593b06949), (160, 0x9d4b272c37eaff5a), (168, 0xc23eca965aa5e33f),
    (176, 0x43d8f50662db9366), (184, 666666), (192, 0x400000746a528800), (208, 5556662), (216, 11113323), (224, 5556662)]
def vaultWords : List (Nat × UInt64) :=
  [(0, 0x1baccfee688e2863), (8, 0x84565c77a9adde4d), (16, 0x3320ec72e326d065), (24, 0xc7802d68528937e0), (32, 0xfc6504003cae82c),
    (40, 0x1dc0c68f3e487d8), (48, 0xed0e03b97b94062a), (56, 0x800f7cc722d62eff), (64, 1059461615), (104, 4294967296)]

def dex : ChainAcct := ⟨dexKey, coreProgram, 1056640, bytes 80 dexWords, false⟩
def mkt : ChainAcct := ⟨mktKey, coreProgram, 2966720, bytes 456 mktWords, false⟩
def pool : ChainAcct := ⟨poolKey, coreProgram, 5242560, bytes 904 poolWords, false⟩
def trader : ChainAcct := ⟨traderKey, coreProgram, 5242560, bytes 904 traderWords, false⟩
def vault : ChainAcct := ⟨vaultKey, splTokenProgId, 1488440, bytes 165 vaultWords, false⟩

def accounts : List ChainAcct := [dex, mkt, pool, trader, vault]
def state : Chain := WitnessAuto.mkChain 1046 accounts

/-- The two positions: 0.666666 coins at 50 dollars, the pool short and the trader long. -/
def short : Rec.Leg := ⟨1, SIDE_SHORT, 0, 0, 1, mktKey, 666666, 0x3fffff8b95ad7800, 0, 5556662, 11113323, 5556662⟩
def long : Rec.Leg := ⟨1, SIDE_LONG, 0, 0, 1, mktKey, 666666, 0x400000746a528800, 0, 5556662, 11113323, 5556662⟩

/-! ### Which accounts there are -/

theorem either (k : Pubkey) : (∃ a ∈ accounts, a.key = k ∧ state.acctOrEmpty k = a) ∨ (state.acctOrEmpty k).owner ≠ coreProgram := by
  cases f : state.accts k with
  | some a =>
    have f' : accounts.find? (fun b => b.key == k) = some a := f
    exact .inl ⟨a, List.mem_of_find?_eq_some f', by simpa only [beq_iff_eq] using List.find?_some f', by simp only [Chain.acctOrEmpty, f]⟩
  | none =>
    refine .inr ?_
    simp only [Chain.acctOrEmpty, f]
    decide

theorem only_market {k : Pubkey} (is : MarketOf state coreProgram dexKey k) : k = mktKey := by
  rcases either k with ⟨a, m, rfl, e⟩ | no
  · have size := is.2.1
    have owner := is.1
    rw [e] at size owner
    simp only [accounts, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl
    · exact absurd ((bytes_size ..).symm.trans size) (by decide)
    · rfl
    · exact absurd ((bytes_size ..).symm.trans size) (by decide)
    · exact absurd ((bytes_size ..).symm.trans size) (by decide)
    · exact absurd owner (by decide)
  · exact absurd is.1 no

theorem only_portfolio {k : Pubkey} (is : PortfolioOf state coreProgram dexKey k) : k ∈ [poolKey, traderKey] := by
  rcases either k with ⟨a, m, rfl, e⟩ | no
  · have size := is.2.1
    have owner := is.1
    rw [e] at size owner
    simp only [accounts, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl
    · exact absurd ((bytes_size ..).symm.trans size) (by decide)
    · exact absurd ((bytes_size ..).symm.trans size) (by decide)
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact absurd owner (by decide)
  · exact absurd is.1 no

/-! ### What the bytes hold

The numbers of the market and of the two portfolios are written out once and read once; everything else is about these. -/

def marketHolds : Rec.Market where
  status := STATUS_ACTIVE
  reserved := 0
  maxFrontBps := 0
  marketId := 1
  dex := dexKey
  oracleAuth := ⟨0x940b748ccbc80801, 0x19d28ac074682688, 0xfc508fecfddb8d8a, 0xbfdd3dd890cdb0d9⟩
  rewardRecipient := ⟨0xf0afa891bd241572, 0x61f7598ab695c8ac, 0x465121e4769c8187, 0xa016865104f10248⟩
  insuranceAuth := Pubkey.zero
  bufferAuth := ⟨0xe70dd1af182784fa, 0x4e51d7bab2efe007, 0x7a99750681d3d050, 0x3e9b7c52020a3c58⟩
  rentTo := ⟨0x5d490db77410c148, 0x90dd515850e1f31c, 0x23c8cab85bbbaa92, 0xac20999c7769500c⟩
  imBps := 3334
  mmBps := 1667
  liqFeeBps := 50
  tradeFeeBps := 10
  maxMoveBps := 75
  maxOi := 400000000
  minMm := 10000
  maxStaleness := 9000
  fundingCfg := 0
  markPrice := 50000000
  lastOracleSlot := 1046
  premiumEwma := PREM_ZERO
  kLong := 0x400000746a528800
  kShort := 0x3fffff8b95ad7800
  oiLong := 666666
  oiShort := 666666
  rawBasisLong := 666666
  rawBasisShort := 666666
  activeLegs := 2
  realizedPool := 0
  insurance := 0
  totalPosPnl := 0
  insFronted := 0
  buffer := 4000000
  rewardAccrued := 0
  resolvedNum := 0
  resolvedDen := 0
  remLong := 0
  remShort := 0
  premiumSlot := 1008
  fundingOwed := PREM_ZERO

def poolHolds : Rec.Portfolio :=
  ⟨0, dexKey, ⟨0xe70dd1af182784fa, 0x4e51d7bab2efe007, 0x7a99750681d3d050, 0x3e9b7c52020a3c58⟩,
    ⟨0x6955b639483b5797, 0x8390093307bd3716, 0x93d4b7281cb2d43d, 0xb9dc386393003520⟩, 50009954, 5556662, 5556662, 11113323⟩
def traderHolds : Rec.Portfolio :=
  ⟨0, dexKey, ⟨0xb08246e00ac4e1fe, 0x8ea32b4e710fdb45, 0xaeac8ad1f41d90e1, 0x95602603513c27a5⟩, Pubkey.zero, 994338337, 5556662, 5556662, 11113323⟩

local macro "reads" : tactic => `(tactic| (
  simp only [Rec.Market.readBytes, Rec.Portfolio.readBytes, byteArrayReadPubkey, word_fast, byteArrayReadU32, byteArrayReadU16, read_byte]
  decide +kernel))

theorem market_reads : Rec.Market.readBytes (bytes 456 mktWords) = marketHolds ∧ byteArrayReadU32 (bytes 456 mktWords) 0 = Rec.Market.marker := by
  constructor <;> reads
theorem pool_reads : Rec.Portfolio.readBytes (bytes 904 poolWords) = poolHolds ∧ byteArrayReadU32 (bytes 904 poolWords) 0 = Rec.Portfolio.marker := by
  constructor <;> reads
theorem trader_reads : Rec.Portfolio.readBytes (bytes 904 traderWords) = traderHolds ∧ byteArrayReadU32 (bytes 904 traderWords) 0 = Rec.Portfolio.marker := by
  constructor <;> reads
theorem pool_places : ∀ j < 8, positionIn (bytes 904 poolWords) j = if j = 0 then short else noPosition := by
  simp only [leg_fast]; decide +kernel
theorem trader_places : ∀ j < 8, positionIn (bytes 904 traderWords) j = if j = 0 then long else noPosition := by
  simp only [leg_fast]; decide +kernel

theorem at_market : state.acctOrEmpty mktKey = mkt := by rfl
theorem at_pool : state.acctOrEmpty poolKey = pool := by rfl
theorem at_trader : state.acctOrEmpty traderKey = trader := by rfl
theorem at_dex : state.acctOrEmpty dexKey = dex := by rfl
theorem at_vault : state.acctOrEmpty vaultKey = vault := by rfl

theorem market_is : marketAt state mktKey = marketHolds := by unfold marketAt; rw [at_market]; exact market_reads.1
theorem pool_is : portfolioAt state poolKey = poolHolds := by unfold portfolioAt; rw [at_pool]; exact pool_reads.1
theorem trader_is : portfolioAt state traderKey = traderHolds := by unfold portfolioAt; rw [at_trader]; exact trader_reads.1

theorem is_market : MarketOf state coreProgram dexKey mktKey := by
  unfold MarketOf; rw [market_is, at_market]; exact ⟨rfl, bytes_size .., market_reads.2, rfl⟩
theorem is_pool : PortfolioOf state coreProgram dexKey poolKey := by
  unfold PortfolioOf; rw [pool_is, at_pool]; exact ⟨rfl, bytes_size .., pool_reads.2, rfl⟩
theorem is_trader : PortfolioOf state coreProgram dexKey traderKey := by
  unfold PortfolioOf; rw [trader_is, at_trader]; exact ⟨rfl, bytes_size .., trader_reads.2, rfl⟩
theorem is_dex : DexOf state coreProgram dexKey := by
  unfold DexOf; rw [at_dex]; exact ⟨rfl, bytes_size .., show byteArrayReadU32 (bytes 80 dexWords) 0 = _ by reads⟩

/-- A portfolio with one position in its first place. -/
theorem one_place {d : ByteArray} {l : Rec.Leg} (places : ∀ j < 8, positionIn d j = if j = 0 then l else noPosition) (taken : l.active ≠ 0) :
    ((List.range 8).map (positionIn d)).filter (·.active ≠ 0) = [l] ∧
      (∀ f : Rec.Leg → UInt64, sumOf f d = (f l).toNat) ∧ ∀ j < 8, (positionIn d j).active = 0 → positionIn d j = noPosition := by
  unfold sumOf
  generalize positionIn d = p at places ⊢
  have all : (List.range 8).map p = l :: List.replicate 7 noPosition :=
    (List.map_congr_left fun j m => places j (List.mem_range.mp m)).trans rfl
  have empty : noPosition.active = 0 := rfl
  refine ⟨?_, fun f => ?_, fun j small none => ?_⟩
  · rw [all]
    simp [List.replicate, taken, empty]
  · have each : (List.range 8).map (fun j => let l := p j; if l.active = 0 then 0 else (f l).toNat) =
        ((List.range 8).map p).map fun l => if l.active = 0 then 0 else (f l).toNat := by rw [List.map_map]; rfl
    rw [show Percolator.MAX_LEGS.toNat = 8 from rfl, each, all]
    simp [List.replicate, taken, empty]
  · rw [places j small] at none ⊢
    split at none
    · exact absurd none taken
    · next h => rw [ite_eq_right h]

theorem holds_short : positions state poolKey = [short] := by unfold positions; rw [at_pool]; exact (one_place pool_places (by decide)).1
theorem holds_long : positions state traderKey = [long] := by unfold positions; rw [at_trader]; exact (one_place trader_places (by decide)).1

theorem sums_exact {d : ByteArray} {l : Rec.Leg} {h : Rec.Portfolio} (places : ∀ j < 8, positionIn d j = if j = 0 then l else noPosition)
    (taken : l.active ≠ 0 ∧ l.side ≠ SIDE_FLAT) (head : Rec.Portfolio.readBytes d = h)
    (same : h.totalLockedMm = l.lockedMm ∧ h.totalMm = l.cachedMm ∧ h.totalIm = l.cachedIm) : SumsExact d := by
  obtain ⟨-, sum, -⟩ := one_place places taken.1
  unfold SumsExact
  rw [head]
  refine ⟨by rw [sum, same.1], by rw [sum, same.2.1], by rw [sum, same.2.2], fun j small => ?_⟩
  dsimp only
  rw [places j small]
  split
  · exact fun no => absurd no (not_or.mpr taken)
  · exact fun _ => ⟨rfl, rfl, rfl⟩

theorem sums : ∀ p ∈ [poolKey, traderKey], SumsExact (state.acctOrEmpty p).data ∧
    ∀ j < 8, (positionIn (state.acctOrEmpty p).data j).active = 0 → positionIn (state.acctOrEmpty p).data j = noPosition := by
  intro p m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · rw [at_pool]; exact ⟨sums_exact pool_places (by decide) pool_reads.1 (by decide), (one_place pool_places (by decide)).2.2⟩
  · rw [at_trader]; exact ⟨sums_exact trader_places (by decide) trader_reads.1 (by decide), (one_place trader_places (by decide)).2.2⟩

theorem limits : Limits marketHolds := by unfold Limits; decide +kernel
theorem sides : let m := marketAt state mktKey
    heldIn state [poolKey, traderKey] mktKey (units SIDE_LONG) ≤ m.rawBasisLong.toNat ∧
    heldIn state [poolKey, traderKey] mktKey (units SIDE_SHORT) ≤ m.rawBasisShort.toNat ∧
    heldIn state [poolKey, traderKey] mktKey (·.posPnl.toNat) ≤ m.totalPosPnl.toNat ∧
    heldIn state [poolKey, traderKey] mktKey (fun l => if l.side = SIDE_FLAT then 0 else 1) ≤ m.activeLegs.toNat := by
  simp only [heldIn, List.map_cons, List.map_nil, holds_short, holds_long, market_is]
  decide +kernel

theorem no_market {p : Pubkey} (is : PortfolioOf state coreProgram dexKey p) : ¬ MarketOf state coreProgram dexKey p := fun h =>
  absurd (is.2.1.symm.trans h.2.1) (by decide)
theorem money : owedByAll state coreProgram dexKey [mktKey, poolKey, traderKey] = 1059461615 ∧ tokens state vaultKey = 1059461615 := by
  constructor
  · have a : owedBy state coreProgram dexKey mktKey = 4000000 := by unfold owedBy; rw [ite_eq_left is_market, market_is]; rfl
    have b : owedBy state coreProgram dexKey poolKey = 55566616 := by
      unfold owedBy; rw [ite_eq_right (no_market is_pool), ite_eq_left is_pool, pool_is]; rfl
    have c : owedBy state coreProgram dexKey traderKey = 999894999 := by
      unfold owedBy; rw [ite_eq_right (no_market is_trader), ite_eq_left is_trader, trader_is]; rfl
    unfold owedByAll
    simp only [List.map_cons, List.map_nil, a, b, c]
    rfl
  · unfold tokens
    rw [at_vault, ite_eq_left (.inl rfl)]
    change (byteArrayReadU64 (bytes 165 vaultWords) 64).toNat = _
    rw [word_fast]
    decide +kernel

theorem sane : Sane state coreProgram dexKey := by
  refine ⟨fun ps once all k hk => ?_, fun p hp => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · obtain rfl := only_market hk
    have less (f : Rec.Leg → Nat) : heldIn state ps mktKey f ≤ heldIn state [poolKey, traderKey] mktKey f :=
      sum_only _ _ ps once fun p m no => absurd (only_portfolio (all p m)) no
    obtain ⟨a, b, c, d⟩ := sides
    exact ⟨Nat.le_trans (less _) a, Nat.le_trans (less _) b, Nat.le_trans (less _) c, Nat.le_trans (less _) d⟩
  · have mine := only_portfolio hp
    obtain ⟨exact_, free⟩ := sums p mine
    refine ⟨exact_, free, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
    rcases mine with rfl | rfl
    · rw [holds_short]
      refine ⟨by simp, fun l m => ?_⟩
      cases List.mem_singleton.mp m
      refine ⟨is_market, ?_⟩
      change _ = (marketAt state mktKey).marketId ∧ _ ∧ _ ∧ _ ∧ (_ → (marketAt state mktKey).status ≠ _) ∧ _
      rw [market_is]
      decide
    · rw [holds_long]
      refine ⟨by simp, fun l m => ?_⟩
      cases List.mem_singleton.mp m
      refine ⟨is_market, ?_⟩
      change _ = (marketAt state mktKey).marketId ∧ _ ∧ _ ∧ _ ∧ (_ → (marketAt state mktKey).status ≠ _) ∧ _
      rw [market_is]
      decide
  · obtain rfl := only_market hk
    rw [market_is]
    exact ⟨limits, by decide⟩
  · rcases hk with ⟨rfl, -⟩ | hk | hk
    · rw [at_dex]; decide
    · rw [only_market hk, at_market]; decide
    · have m := only_portfolio hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · rw [at_pool]; decide
      · rw [at_trader]; decide

theorem covered : VaultCovers state coreProgram dexKey vaultKey := by
  intro ks once
  rw [money.2, ← money.1]
  refine sum_only _ _ ks once fun k _ no => ?_
  unfold owedBy
  rw [ite_eq_right fun h => no (by rw [only_market h]; exact List.mem_cons_self),
    ite_eq_right fun h => no (List.mem_cons_of_mem _ (only_portfolio h))]

/-! ### The theorem speaks about this state -/

theorem state_met : Waiting state coreProgram dexKey vaultKey mktKey poolKey short where
  sane := sane
  covers := covered
  few := by rw [money.2]; decide
  isDex := is_dex
  market := is_market
  calm := by rw [market_is]; exact ⟨limits, rfl, by decide, by decide⟩
  past := by rw [market_is]; decide
  portfolio := is_pool
  one := holds_short
  place := rfl
  settled := by
    unfold UpToDate Settled
    rw [holds_short]
    refine ⟨fun l m => ?_, fun l m => ?_, .inr fun l m => ?_⟩ <;> cases List.mem_singleton.mp m
    · intro _
      change short.entryK = index (marketAt state mktKey) _ ∧ _ = mm short (marketAt state mktKey) ∧ _ = im short (marketAt state mktKey)
      rw [market_is]
      decide +kernel
    · change payable (marketAt state mktKey) (marketAt state mktKey).totalPosPnl.toNat _ = 0 ∧ _
      rw [market_is]
      decide +kernel
    · rfl
  locked := by rw [pool_is]; decide
  oracle := by
    rw [market_is]
    refine ⟨by decide, ?_⟩
    rw [show state.acctOrEmpty marketHolds.oracleAuth = emptyChainAcct marketHolds.oracleAuth from rfl]
    decide
  vaultApart := by decide

/-- **The shares of the tested run can wait for any number of slots**, here with a price every 19 slots as in the test, up to the last slots
    that the clock of 64 bits can count: the trader still has the position, and the pool's account is unchanged. -/
theorem tested_shares_wait (slots : Nat) (clock : slots < 2 ^ 64 - 1065) :
    ∃ n c', Prices coreProgram mktKey 19 n state c' ∧ 1046 + slots ≤ c'.slot.toNat ∧ (marketAt c' mktKey).lastOracleSlot = c'.slot ∧
      positions c' traderKey = [long] ∧ c'.acctOrEmpty poolKey = pool ∧ c'.acctOrEmpty vaultKey = vault ∧
      ∀ room s arr data program, Asked room s arr data program → Reads s arr program c' poolKey →
        ∀ t, Wrapper.settleLocked arr data program s ≠ .ok () t := by
  have now : state.slot.toNat = 1046 := rfl
  have distance : (19 : UInt64).toNat = 19 := rfl
  obtain ⟨n, c', run, long_, last, only, -, -, r, -, -, -, -, -, same, never⟩ :=
    locked_shares_wait state_met slots 19 (by decide) (by omega)
  refine ⟨n, c', run, by omega, last, ?_, (only _ (by decide)).trans at_pool, (only _ (by decide)).trans at_vault,
    fun room s arr data program asked reads => never room s arr data program asked fun x m reached => ?_⟩
  · unfold positions
    rw [only _ (by decide)]
    exact holds_long
  · have e : portfolioAt r.after poolKey = portfolioAt c' poolKey := by unfold portfolioAt; rw [same poolKey]
    rw [e]
    exact reads x m reached

/-! ### The settlement with these figures -/

section
open PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper PerpUpG0004.LpCohortSettled PerpUpG0004.LpCohortChecks
open PerpUpG0004.LpCollected (role)
open PerpUpG0004.CallFrame (Sized)
open PerpUpG0004.CurveChecks (arr base room after)

/-- Where the premises about the accounts read: the list of the accounts, their keys and their lengths. -/
def looked : List UInt64 := all17.map (arr + 8 * ·) ++ all17.map (base · + 8) ++ all17.map (base · + 80)

/-- A state in which `premises_of` finds what it needs. -/
structure Ready (s : SvmState) : Prop where
  sp : s.stackSp = 0x200004000
  slots : ∀ i ∈ all17, role s arr i = base i
  names : ∀ i ∈ compared, s.readU64 (base i + 8) = first i
  sized : ∀ i ∈ all17, Sized room s (base i)

/-- A word written elsewhere leaves it so. -/
theorem Ready.write {s : SvmState} (h : Ready s) (p v : UInt64)
    (clear : p.toNat + 8 < 2 ^ 64 ∧ ∀ q ∈ looked, q.toNat + 8 ≤ 2 ^ 64 ∧ (p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat)) : Ready (s.writeU64 p v) := by
  have same (q : UInt64) (m : q ∈ looked) : (s.writeU64 p v).readU64 q = s.readU64 q :=
    read64_same (clear.2 q m).1 fun a lo hi => (wrote64 s clear.1).mem a (by
      have apart := (clear.2 q m).2
      clear m clear
      omega)
  have few : ∀ i ∈ compared, i ∈ all17 := by simp [compared, all17]
  refine ⟨h.sp, fun i m => ?_, fun i m => ?_, fun i m => ?_⟩
  · exact (same _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem m)))).trans (h.slots i m)
  · exact (same _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (few i m))))).trans (h.names i m)
  · obtain ⟨o, a, b, c⟩ := h.sized i m
    exact ⟨o, a, by rw [same _ (List.mem_append_right _ (List.mem_map_of_mem m))]; exact b, c⟩

/-- The settlement of LpCohortChecks.lean in an active market without a reward, with the pool's figures of the tested run and
    no ordinary share. The pool has `margin` locked and the initial margin `im`. -/
def asking (margin im : UInt64) : SvmState :=
  (((((((cohortWorld.writeU64 (base 3 + 88) marketMagic.toUInt64).writeU64 (base 3 + 88 + Mkt.rewardAccrued) 0).writeU64 (base 1 + 88 + Pool.feeCarry) 0).writeU64
    (base 1 + 88 + Pool.lockedShares) 11111285924).writeU64 (base 4 + 88 + Pfl.capital) 50009954).writeU64 (base 4 + 88 + Pfl.lockedMm) margin).writeU64
    (base 4 + 88 + Pfl.im) im).writeU64 (base 2 + 88 + mintSupply) 0

/-- **`Asked` can hold**, with the figures of the tested run. -/
theorem asked_met (margin im : UInt64) : Asked room (asking margin im) arr data program := by
  have start : Ready cohortWorld := ⟨world_is.1, world_reads.1, world_reads.2.1, world_reads.2.2.2⟩
  have clear {p : UInt64} (yes : (decide (p.toNat + 8 < 2 ^ 64) && looked.all fun q => decide (q.toNat + 8 ≤ 2 ^ 64 ∧ (p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat))) = true) :
      p.toNat + 8 < 2 ^ 64 ∧ ∀ q ∈ looked, q.toNat + 8 ≤ 2 ^ 64 ∧ (p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) := by
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp yes
    exact ⟨of_decide_eq_true a, fun q m => of_decide_eq_true (List.all_eq_true.mp b q m)⟩
  have h : Ready (asking margin im) := (((((((start.write _ _ (clear (by decide +kernel))).write _ _ (clear (by decide +kernel))).write _ _ (clear (by decide +kernel))).write _ _ (clear (by decide +kernel))).write _ _ (clear (by decide +kernel))).write _ _ (clear (by decide +kernel))).write _ _ (clear (by decide +kernel))).write _ _ (clear (by decide +kernel))
  obtain ⟨a, b, c, d, e⟩ := premises_of h.sp h.slots h.names h.sized
  refine ⟨a, b, c, d, e, ?_⟩
  unfold supplyOf
  rw [h.slots 2 (by decide)]
  exact SvmState.readU64_writeU64_same ..

def refusedWith (code : UInt64) (r : SvmStep Unit) : Bool := match r with | .ok _ _ => false | .err e _ => e == code

/- It is refused for want of free money, the error that the test sees, and the locked margin is read as `Reads` asks. Without margin the
   same settlement is accepted and pays everything. -/
#guard refusedWith errIlliquid (settle (asking 5556662 11113323))
#guard match started arr program (asking 5556662 11113323) with
  | .ok _ m => marginOf m (role (asking 5556662 11113323) arr) == 5556662
  | .err _ _ => false
#guard after (settle (asking 0 0)) fun t => setAside t (role (asking 0 0) arr) == 50009954
example : (portfolioAt state poolKey).totalIm = 11113323 ∧ (portfolioAt state poolKey).totalLockedMm = 5556662 ∧
    (portfolioAt state poolKey).capital = 50009954 := by rw [pool_is]; decide
end

end PerpUpG0004.LpWaitingChecks
