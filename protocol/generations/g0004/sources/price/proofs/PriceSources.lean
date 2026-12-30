-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import PerpUpG0004.PriceStep

/-!
# Only the bound sources are accepted

`PoolIs` says what a Raydium AMM v4 pool and its accounts are when the program takes a look at them, `CpmmIs` what a
Raydium CPMM pool and its accounts are, and `LegIs` that a leg is one of the two, by its venue.
-/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)

namespace PerpUpG0004.PriceSources
open PerpUpG0004.Price PerpUpG0004.PriceRuns PerpUpG0004.PriceStep

/-! The conditions that the program joins without a branch. -/

theorem either_is (a b : Bool) : either a b = (a || b) := by cases a <;> cases b <;> decide
theorem both_is (a b : Bool) : both a b = (a && b) := by cases a <;> cases b <;> decide
theorem implies_is (a b : Bool) : PerpUpG0004.Price.implies a b = (!a || b) := by cases a <;> cases b <;> decide

theorem isKey_is (a b : Pubkey) : isKey a b = decide (a = b) := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  rw [Bool.eq_iff_iff]
  simp [isKey, UInt64.or_eq_zero_iff, UInt64.xor_eq_zero_iff, and_assoc]

/-- The account at `pool` is a Raydium AMM v4 pool that swaps and keeps no orders. The three accounts are its own: its
two vaults, which are initialized token accounts of its two mints, not frozen, and its LP mint. `p` is what the program
takes from them: of each vault the amount less what the pool owes to Raydium, which is above zero, and the two counts of
LP tokens. -/
structure PoolIs {n : Nat} (x : Inputs (Fin n)) (pool coinVault pcVault lpMint : Fin n) (time : UInt64)
    (p : PoolSeen) : Prop where
  owner : (x.acct pool).owner = Ids.RAYDIUM
  size : UInt64.ofNat (x.acct pool).data.size = 752
  coinSize : UInt64.ofNat (x.acct coinVault).data.size = 165
  pcSize : UInt64.ofNat (x.acct pcVault).data.size = 165
  status : byteArrayReadU64 (x.acct pool).data 0 = 6 ∨
    byteArrayReadU64 (x.acct pool).data 0 = 7 ∧ byteArrayReadU64 (x.acct pool).data 224 ≤ time
  coinKey : x.key coinVault = byteArrayReadPubkey (x.acct pool).data 336
  pcKey : x.key pcVault = byteArrayReadPubkey (x.acct pool).data 368
  coinToken : (x.acct coinVault).owner = Ids.TOKEN
  pcToken : (x.acct pcVault).owner = Ids.TOKEN
  coinState : byteArrayRead (x.acct coinVault).data 108 = 1
  pcState : byteArrayRead (x.acct pcVault).data 108 = 1
  coinMint : byteArrayReadPubkey (x.acct coinVault).data 0 = byteArrayReadPubkey (x.acct pool).data 400
  pcMint : byteArrayReadPubkey (x.acct pcVault).data 0 = byteArrayReadPubkey (x.acct pool).data 432
  lpKey : x.key lpMint = byteArrayReadPubkey (x.acct pool).data 464
  lpToken : (x.acct lpMint).owner = Ids.TOKEN
  lpState : byteArrayRead (x.acct lpMint).data 45 = 1
  coinAbove : byteArrayReadU64 (x.acct pool).data 192 < byteArrayReadU64 (x.acct coinVault).data 64
  pcAbove : byteArrayReadU64 (x.acct pool).data 200 < byteArrayReadU64 (x.acct pcVault).data 64
  seen : p = ⟨byteArrayReadU64 (x.acct coinVault).data 64 - byteArrayReadU64 (x.acct pool).data 192,
    byteArrayReadU64 (x.acct pcVault).data 64 - byteArrayReadU64 (x.acct pool).data 200,
    byteArrayReadU64 (x.acct pool).data 720, byteArrayReadU64 (x.acct lpMint).data 36,
    byteArrayReadU64 (x.acct coinVault).data 64 - byteArrayReadU64 (x.acct pool).data 192,
    byteArrayReadU64 (x.acct pcVault).data 64 - byteArrayReadU64 (x.acct pool).data 200,
    byteArrayReadU64 (x.acct coinVault).data 64 - byteArrayReadU64 (x.acct pool).data 192,
    byteArrayReadU64 (x.acct pcVault).data 64 - byteArrayReadU64 (x.acct pool).data 200⟩

theorem readPool_ok {n l : Nat} {x : Inputs (Fin n)} {pool coinVault pcVault lpMint : Fin n} {time : UInt64}
    {p : PoolSeen} (h : (readPool (l := l) pool coinVault pcVault lpMint time).eval x = .ok p) :
    PoolIs x pool coinVault pcVault lpMint time p := by
  unfold readPool readLp at h
  query_ok [keyEqConst, Query.size] at h
  obtain ⟨h1, s1, s2, s3, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, ⟨h11, h12, _, h13, rfl⟩, ⟨h14, h15⟩, h16⟩ := h
  exact ⟨h1, s1, s2, s3, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16.symm⟩

/-- A token account or mint of exactly `base` bytes, or a longer one of Token-2022 whose byte 165 names it as
`type_`. -/
def Shaped {n : Nat} (x : Inputs (Fin n)) (account : Fin n) (base : UInt64) (type_ : UInt8) : Prop :=
  UInt64.ofNat (x.acct account).data.size = base ∨ (x.acct account).owner = Ids.TOKEN_2022 ∧
    UInt64.ofNat (x.acct account).data.size > 165 ∧ byteArrayRead (x.acct account).data 165 = type_

theorem checkShape_ok {n l : Nat} {x : Inputs (Fin n)} {account : Fin n} {base err : UInt64} {type_ : UInt8} {u : Unit}
    (h : (checkShape (l := l) account base type_ err).eval x = .ok u) : Shaped x account base type_ := by
  unfold checkShape at h
  query_ok [readOwner, Query.size] at h
  simp only [either_is, both_is, isKey_is, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with exact | ⟨new, longer, named⟩
  · exact .inl exact
  · have past : UInt64.ofNat (x.acct account).data.size > 165 := by simpa [Ext.typeAt] using longer
    exact .inr ⟨new, past, by simpa [pick, past, Ext.typeAt] using named⟩

/-- The account at `pool` is a Raydium CPMM pool whose swaps are allowed and open. The three accounts are its own: its
two vaults, which are initialized token accounts of its two mints, not frozen, each of the token program that the pool
names for it, SPL Token or Token-2022, and its LP mint. `p` is what the program takes from them: of each vault the
amount less the protocol's, the fund's and the creator's fees, which is not zero, and the two counts of LP tokens. -/
structure CpmmIs {n : Nat} (x : Inputs (Fin n)) (pool coinVault pcVault lpMint : Fin n) (time : UInt64)
    (p : PoolSeen) : Prop where
  owner : (x.acct pool).owner = Ids.RAYDIUM_CPMM
  size : UInt64.ofNat (x.acct pool).data.size = 637
  discriminator : byteArrayReadU64 (x.acct pool).data 0 = Cpmm.discriminator
  swaps : byteArrayRead (x.acct pool).data 329 &&& 4 = 0
  openTime : byteArrayReadU64 (x.acct pool).data 373 ≤ time
  coinKey : x.key coinVault = byteArrayReadPubkey (x.acct pool).data 72
  pcKey : x.key pcVault = byteArrayReadPubkey (x.acct pool).data 104
  coinProgram : (x.acct coinVault).owner = byteArrayReadPubkey (x.acct pool).data 232
  pcProgram : (x.acct pcVault).owner = byteArrayReadPubkey (x.acct pool).data 264
  coinToken : (x.acct coinVault).owner = Ids.TOKEN ∨ (x.acct coinVault).owner = Ids.TOKEN_2022
  pcToken : (x.acct pcVault).owner = Ids.TOKEN ∨ (x.acct pcVault).owner = Ids.TOKEN_2022
  coinState : byteArrayRead (x.acct coinVault).data 108 = 1
  pcState : byteArrayRead (x.acct pcVault).data 108 = 1
  coinShape : Shaped x coinVault 165 2
  pcShape : Shaped x pcVault 165 2
  coinMint : byteArrayReadPubkey (x.acct coinVault).data 0 = byteArrayReadPubkey (x.acct pool).data 168
  pcMint : byteArrayReadPubkey (x.acct pcVault).data 0 = byteArrayReadPubkey (x.acct pool).data 200
  lpKey : x.key lpMint = byteArrayReadPubkey (x.acct pool).data 136
  lpToken : (x.acct lpMint).owner = Ids.TOKEN
  lpState : byteArrayRead (x.acct lpMint).data 45 = 1
  coinSome : netOf (byteArrayReadU64 (x.acct coinVault).data 64) (byteArrayReadU64 (x.acct pool).data 341)
    (byteArrayReadU64 (x.acct pool).data 357) (byteArrayReadU64 (x.acct pool).data 397) ≠ 0
  pcSome : netOf (byteArrayReadU64 (x.acct pcVault).data 64) (byteArrayReadU64 (x.acct pool).data 349)
    (byteArrayReadU64 (x.acct pool).data 365) (byteArrayReadU64 (x.acct pool).data 405) ≠ 0
  seen : p = ⟨netOf (byteArrayReadU64 (x.acct coinVault).data 64) (byteArrayReadU64 (x.acct pool).data 341)
      (byteArrayReadU64 (x.acct pool).data 357) (byteArrayReadU64 (x.acct pool).data 397),
    netOf (byteArrayReadU64 (x.acct pcVault).data 64) (byteArrayReadU64 (x.acct pool).data 349)
      (byteArrayReadU64 (x.acct pool).data 365) (byteArrayReadU64 (x.acct pool).data 405),
    byteArrayReadU64 (x.acct pool).data 333, byteArrayReadU64 (x.acct lpMint).data 36,
    netOf (byteArrayReadU64 (x.acct coinVault).data 64) (byteArrayReadU64 (x.acct pool).data 341)
      (byteArrayReadU64 (x.acct pool).data 357) (byteArrayReadU64 (x.acct pool).data 397),
    netOf (byteArrayReadU64 (x.acct pcVault).data 64) (byteArrayReadU64 (x.acct pool).data 349)
      (byteArrayReadU64 (x.acct pool).data 365) (byteArrayReadU64 (x.acct pool).data 405),
    netOf (byteArrayReadU64 (x.acct coinVault).data 64) (byteArrayReadU64 (x.acct pool).data 341)
      (byteArrayReadU64 (x.acct pool).data 357) (byteArrayReadU64 (x.acct pool).data 397),
    netOf (byteArrayReadU64 (x.acct pcVault).data 64) (byteArrayReadU64 (x.acct pool).data 349)
      (byteArrayReadU64 (x.acct pool).data 365) (byteArrayReadU64 (x.acct pool).data 405)⟩

theorem checkHolding_ok {n l : Nat} {x : Inputs (Fin n)} {vault : Fin n} {u : Unit}
    (h : (checkHolding (l := l) vault).eval x = .ok u) :
    ((x.acct vault).owner = Ids.TOKEN ∨ (x.acct vault).owner = Ids.TOKEN_2022) ∧
      Shaped x vault Tok.accountSize Ext.account := by
  unfold checkHolding at h
  query_ok [readOwner, Query.size] at h
  simp only [either_is, both_is, isKey_is, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨token, shape⟩ := h
  refine ⟨token, ?_⟩
  rcases shape with exact | ⟨new, longer, named⟩
  · exact .inl exact
  · have past : UInt64.ofNat (x.acct vault).data.size > 165 := by simpa [Ext.typeAt] using longer
    exact .inr ⟨new, past, by simpa [pick, past, Ext.typeAt] using named⟩

theorem readCpmm_ok {n l : Nat} {x : Inputs (Fin n)} {pool coinVault pcVault lpMint : Fin n} {time : UInt64}
    {p : PoolSeen} (h : (readCpmm (l := l) pool coinVault pcVault lpMint time).eval x = .ok p) :
    CpmmIs x pool coinVault pcVault lpMint time p := by
  unfold readCpmm readLp at h
  simp only [both_is] at h
  query_ok [keyEqConst, Query.size] at h
  obtain ⟨h1, s1, d, ⟨st, op⟩, k1, k2, o1, o2, h3, h4, v1, v2, m1, m2, _, ⟨lk, lo, _, ls, rfl⟩,
    ⟨c1, c2⟩, same⟩ := h
  exact ⟨h1, s1, d, st, op, k1, k2, o1, o2, (checkHolding_ok h3).1, (checkHolding_ok h4).1, v1, v2,
    (checkHolding_ok h3).2, (checkHolding_ok h4).2, m1, m2, lk, lo, ls, UInt64.pos_iff_ne_zero.mp c1, UInt64.pos_iff_ne_zero.mp c2, same.symm⟩

/-- A vault of a Whirlpool: the account that the pool names at `key`, an initialized token account, not frozen, of the
mint that the pool names at `mint`. -/
structure VaultIs {n : Nat} (x : Inputs (Fin n)) (pool vault : Fin n) (key mint : Nat) : Prop where
  is : x.key vault = byteArrayReadPubkey (x.acct pool).data key
  token : (x.acct vault).owner = Ids.TOKEN ∨ (x.acct vault).owner = Ids.TOKEN_2022
  shape : Shaped x vault 165 2
  state : byteArrayRead (x.acct vault).data 108 = 1
  of : byteArrayReadPubkey (x.acct vault).data 0 = byteArrayReadPubkey (x.acct pool).data mint

theorem checkVault_ok {n l : Nat} {x : Inputs (Fin n)} {pool vault : Fin n} {key mint : UInt64} {u : Unit}
    (h : (checkVault (l := l) pool vault key mint).eval x = .ok u) : VaultIs x pool vault key.toNat mint.toNat := by
  unfold checkVault at h
  query_ok [] at h
  obtain ⟨is, holding, state, of⟩ := h
  exact ⟨is, (checkHolding_ok holding).1, (checkHolding_ok holding).2, state, of⟩

/-- The account at `pool` is an Orca Whirlpool with active liquidity, and the two vaults are its own. `p` is the ratio
of its stored root (`Concentrated.ratioOfRoot`) with what the vaults hold less the protocol's fees. -/
structure WhirlIs {n : Nat} (x : Inputs (Fin n)) (pool vaultA vaultB : Fin n) (p : PoolSeen) : Prop where
  owner : (x.acct pool).owner = Ids.WHIRLPOOL
  size : UInt64.ofNat (x.acct pool).data.size = 653
  discriminator : byteArrayReadU64 (x.acct pool).data 0 = Whirl.discriminator
  liquidity : byteArrayReadU64 (x.acct pool).data 49 ||| byteArrayReadU64 (x.acct pool).data 57 ≠ 0
  a : VaultIs x pool vaultA 133 101
  b : VaultIs x pool vaultB 213 181
  seen : ∃ r v, (Concentrated.ratioOfRoot (byteArrayReadU64 (x.acct pool).data 73)
      (byteArrayReadU64 (x.acct pool).data 65)).eval = .ok r ∧
    (Concentrated.depthOf (byteArrayReadU64 (x.acct pool).data 57) (byteArrayReadU64 (x.acct pool).data 49)
      (byteArrayReadU64 (x.acct pool).data 73) (byteArrayReadU64 (x.acct pool).data 65)).eval
      = .ok v ∧
    p = ⟨r.first, r.second, 0, 0,
      heldOf (byteArrayReadU64 (x.acct vaultA).data 64) (byteArrayReadU64 (x.acct pool).data 85),
      heldOf (byteArrayReadU64 (x.acct vaultB).data 64) (byteArrayReadU64 (x.acct pool).data 93),
      v.first, v.second⟩

theorem readWhirl_ok {n l : Nat} {x : Inputs (Fin n)} {pool vaultA vaultB : Fin n} {p : PoolSeen}
    (h : (readWhirl (l := l) pool vaultA vaultB).eval x = .ok p) : WhirlIs x pool vaultA vaultB p := by
  unfold readWhirl at h
  query_ok [keyEqConst, Query.size] at h
  obtain ⟨o, s, d, liquid, a, b, price, priced, depth, deeped, rfl⟩ := h
  exact ⟨o, s, d, liquid, checkVault_ok a, checkVault_ok b, price, depth, priced, deeped, rfl⟩

/-- The account at `pool` is a Raydium CLMM pool that allows swaps and is open, with active liquidity, and the two vaults
are its own. `p` is the ratio of its stored root with what the vaults hold less the protocol's and the fund's fees. -/
structure ClmmIs {n : Nat} (x : Inputs (Fin n)) (pool vaultA vaultB : Fin n) (time : UInt64) (p : PoolSeen) : Prop where
  owner : (x.acct pool).owner = Ids.RAYDIUM_CLMM
  size : UInt64.ofNat (x.acct pool).data.size = 1544
  discriminator : byteArrayReadU64 (x.acct pool).data 0 = Cpmm.discriminator
  status : byteArrayRead (x.acct pool).data 389 &&& 16 = 0
  open_ : byteArrayReadU64 (x.acct pool).data 1080 < time
  liquidity : byteArrayReadU64 (x.acct pool).data 237 ||| byteArrayReadU64 (x.acct pool).data 245 ≠ 0
  a : VaultIs x pool vaultA 137 73
  b : VaultIs x pool vaultB 169 105
  seen : ∃ r v, (Concentrated.ratioOfRoot (byteArrayReadU64 (x.acct pool).data 261)
      (byteArrayReadU64 (x.acct pool).data 253)).eval = .ok r ∧
    (Concentrated.depthOf (byteArrayReadU64 (x.acct pool).data 245) (byteArrayReadU64 (x.acct pool).data 237)
      (byteArrayReadU64 (x.acct pool).data 261) (byteArrayReadU64 (x.acct pool).data 253)).eval = .ok v ∧
    p = ⟨r.first, r.second, 0, 0,
      heldOf (heldOf (byteArrayReadU64 (x.acct vaultA).data 64) (byteArrayReadU64 (x.acct pool).data 309))
        (byteArrayReadU64 (x.acct pool).data 1064),
      heldOf (heldOf (byteArrayReadU64 (x.acct vaultB).data 64) (byteArrayReadU64 (x.acct pool).data 317))
        (byteArrayReadU64 (x.acct pool).data 1072),
      v.first, v.second⟩

theorem readClmm_ok {n l : Nat} {x : Inputs (Fin n)} {pool vaultA vaultB : Fin n} {time : UInt64} {p : PoolSeen}
    (h : (readClmm (l := l) pool vaultA vaultB time).eval x = .ok p) : ClmmIs x pool vaultA vaultB time p := by
  unfold readClmm at h
  query_ok [keyEqConst, Query.size] at h
  obtain ⟨o, s, d, ⟨status, open_⟩, liquid, a, b, price, priced, depth, deeped, rfl⟩ := h
  exact ⟨o, s, d, status, open_, liquid, checkVault_ok a, checkVault_ok b, price, depth, priced, deeped, rfl⟩

/-- The account at `pool` is a Meteora DAMM v2 pool that is enabled, in a collect fee mode that is known and the layout
that tracks its amounts, with liquidity, its root strictly inside its range and both amounts above 0, and the two vaults
are its own. `p` is the ratio of its stored root with the two amounts as its reserve figures, and as its depth figures the
amounts (compounding) or what can be sold out of the range (`rangeDepths`), both above 0. -/
structure DammIs {n : Nat} (x : Inputs (Fin n)) (pool vaultA vaultB : Fin n) (p : PoolSeen) : Prop where
  owner : (x.acct pool).owner = Ids.METEORA_DAMM
  size : UInt64.ofNat (x.acct pool).data.size = 1112
  discriminator : byteArrayReadU64 (x.acct pool).data 0 = Pump.discriminator
  status : byteArrayRead (x.acct pool).data 481 = 0
  mode : byteArrayRead (x.acct pool).data 484 ≤ 2
  layout : byteArrayRead (x.acct pool).data 696 = 1
  liquidity : byteArrayReadU64 (x.acct pool).data 360 ||| byteArrayReadU64 (x.acct pool).data 368 ≠ 0
  a : VaultIs x pool vaultA 232 168
  b : VaultIs x pool vaultB 264 200
  above : below (byteArrayReadU64 (x.acct pool).data 432) (byteArrayReadU64 (x.acct pool).data 424)
    (byteArrayReadU64 (x.acct pool).data 464) (byteArrayReadU64 (x.acct pool).data 456) = true
  under : below (byteArrayReadU64 (x.acct pool).data 464) (byteArrayReadU64 (x.acct pool).data 456)
    (byteArrayReadU64 (x.acct pool).data 448) (byteArrayReadU64 (x.acct pool).data 440) = true
  hasA : 0 < byteArrayReadU64 (x.acct pool).data 680
  hasB : 0 < byteArrayReadU64 (x.acct pool).data 688
  deep : 0 < p.coinDepth ∧ 0 < p.pcDepth
  seen : ∃ r v, (Concentrated.ratioOfRoot (byteArrayReadU64 (x.acct pool).data 464)
      (byteArrayReadU64 (x.acct pool).data 456)).eval = .ok r ∧
    (Concentrated.rangeDepths (byteArrayReadU64 (x.acct pool).data 368) (byteArrayReadU64 (x.acct pool).data 360)
      (byteArrayReadU64 (x.acct pool).data 464) (byteArrayReadU64 (x.acct pool).data 456)
      (byteArrayReadU64 (x.acct pool).data 432) (byteArrayReadU64 (x.acct pool).data 424)
      (byteArrayReadU64 (x.acct pool).data 448) (byteArrayReadU64 (x.acct pool).data 440)).eval = .ok v ∧
    p = ⟨r.first, r.second, 0, 0, byteArrayReadU64 (x.acct pool).data 680, byteArrayReadU64 (x.acct pool).data 688,
      pick (byteArrayRead (x.acct pool).data 484 == 2) (byteArrayReadU64 (x.acct pool).data 680) v.first,
      pick (byteArrayRead (x.acct pool).data 484 == 2) (byteArrayReadU64 (x.acct pool).data 688) v.second⟩

theorem readDamm_ok {n l : Nat} {x : Inputs (Fin n)} {pool vaultA vaultB : Fin n} {p : PoolSeen}
    (h : (readDamm (l := l) pool vaultA vaultB).eval x = .ok p) : DammIs x pool vaultA vaultB p := by
  unfold readDamm at h
  simp only [both_is] at h
  query_ok [keyEqConst, Query.size] at h
  obtain ⟨o, s, d, status, mode, layout, liquid, a, b, ⟨above, under⟩, ⟨hasA, hasB⟩, price, priced, depth, deeped, deep,
    rfl⟩ := h
  exact ⟨o, s, d, status, mode, layout, liquid, checkVault_ok a, checkVault_ok b, above, under, hasA, hasB, deep,
    price, depth, priced, deeped, rfl⟩

/-- What the virtual quote amount and the fees of a PumpSwap pool add up to: the amount that prices the pool beyond
what its quote vault holds for it. The program refuses a pool where this is not a word of 64 bits. -/
def boostOf {n : Nat} (x : Inputs (Fin n)) (pool : Fin n) : UInt64 :=
  byteArrayReadU64 (x.acct pool).data 245 +
    (byteArrayReadU64 (x.acct pool).data 271 + byteArrayReadU64 (x.acct pool).data 279)

/-- What the quote vault of a PumpSwap pool holds less the protocol's and the creator's fees. -/
def pumpHeld {n : Nat} (x : Inputs (Fin n)) (pool quoteVault : Fin n) : UInt64 :=
  byteArrayReadU64 (x.acct quoteVault).data 64 - byteArrayReadU64 (x.acct pool).data 271 -
    byteArrayReadU64 (x.acct pool).data 279

/-- The account at `pool` is a PumpSwap pool, and the two vaults and the LP mint are its own. `p` prices the base vault
against the quote vault's amount less the fees plus the boost, and states the reserve without the boost. -/
structure PumpIs {n : Nat} (x : Inputs (Fin n)) (pool baseVault quoteVault lpMint : Fin n) (p : PoolSeen) : Prop where
  owner : (x.acct pool).owner = Ids.PUMPSWAP
  discriminator : byteArrayReadU64 (x.acct pool).data 0 = Pump.discriminator
  base : VaultIs x pool baseVault 139 43
  quote : VaultIs x pool quoteVault 171 75
  lpKey : x.key lpMint = byteArrayReadPubkey (x.acct pool).data 107
  lpToken : (x.acct lpMint).owner = Ids.TOKEN_2022
  lpSize : UInt64.ofNat (x.acct lpMint).data.size = 82
  lpState : byteArrayRead (x.acct lpMint).data 45 = 1
  baseSome : byteArrayReadU64 (x.acct baseVault).data 64 ≠ 0
  protocolBelow : byteArrayReadU64 (x.acct pool).data 271 < byteArrayReadU64 (x.acct quoteVault).data 64
  creatorBelow : byteArrayReadU64 (x.acct pool).data 279 <
    byteArrayReadU64 (x.acct quoteVault).data 64 - byteArrayReadU64 (x.acct pool).data 271
  fits : byteArrayReadU64 (x.acct pool).data 253 +
    pick (boostOf x pool < byteArrayReadU64 (x.acct pool).data 245) 1 0 = 0
  noWrap : pumpHeld x pool quoteVault + boostOf x pool ≥ pumpHeld x pool quoteVault
  seen : p = ⟨byteArrayReadU64 (x.acct baseVault).data 64, pumpHeld x pool quoteVault + boostOf x pool,
    byteArrayReadU64 (x.acct pool).data 203, byteArrayReadU64 (x.acct lpMint).data 36,
    byteArrayReadU64 (x.acct baseVault).data 64, pumpHeld x pool quoteVault,
    byteArrayReadU64 (x.acct baseVault).data 64, pumpHeld x pool quoteVault⟩

theorem readPumpLp_ok {n l : Nat} {x : Inputs (Fin n)} {pool lpMint : Fin n} {supply : UInt64}
    (h : (readPumpLp (l := l) pool lpMint).eval x = .ok supply) :
    x.key lpMint = byteArrayReadPubkey (x.acct pool).data 107 ∧
      (x.acct lpMint).owner = Ids.TOKEN_2022 ∧
      UInt64.ofNat (x.acct lpMint).data.size = 82 ∧ byteArrayRead (x.acct lpMint).data 45 = 1 ∧
      supply = byteArrayReadU64 (x.acct lpMint).data 36 := by
  unfold readPumpLp at h
  query_ok [keyEqConst, Query.size] at h
  obtain ⟨key, token, size, state, rfl⟩ := h
  exact ⟨key, token, size, state, rfl⟩

theorem readPump_ok {n l : Nat} {x : Inputs (Fin n)} {pool baseVault quoteVault lpMint : Fin n} {p : PoolSeen}
    (h : (readPump (l := l) pool baseVault quoteVault lpMint).eval x = .ok p) :
    PumpIs x pool baseVault quoteVault lpMint p := by
  unfold readPump at h
  simp only [both_is] at h
  query_ok [keyEqConst, Query.size] at h
  obtain ⟨o, d, a, b, supply, lp, ⟨nonzero, above, more⟩, fits, wrap, rfl⟩ := h
  obtain ⟨key, token, size, state, rfl⟩ := readPumpLp_ok lp
  exact ⟨o, d, checkVault_ok a, checkVault_ok b, key, token, size, state, UInt64.pos_iff_ne_zero.mp nonzero, above,
    more, fits, wrap, rfl⟩

/-- A minimum that a look passed: `2^k` of the pool's quote, where `k` is not 0. -/
theorem deep_is {depth k : UInt64} (h : deep depth k = true) (small : k < 64) (some_ : k ≠ 0) :
    2 ^ k.toNat ≤ depth.toNat := by
  unfold deep at h
  have zero : (k == 0) = false := beq_eq_false_iff_ne.mpr some_
  have le : (1 : UInt64) <<< k ≤ depth := by simpa [pick, zero] using h
  have narrow : k.toNat < 64 := by simpa using UInt64.lt_iff_toNat_lt.mp small
  have := UInt64.le_iff_toNat_le.mp le
  rwa [UInt64.toNat_shiftLeft, UInt64.toNat_one, Nat.mod_eq_of_lt narrow, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) narrow)] at this

/-- PumpSwap's configuration, where a source has one of its pools: it is that account and stops neither side. -/
def ConfigOpen {n : Nat} (x : Inputs (Fin n)) (config : Fin n) : Prop :=
  x.key config = Ids.PUMPSWAP_CONFIG ∧ byteArrayRead (x.acct config).data 56 &&& 0x18 = 0

theorem checkConfig_ok {n l : Nat} {x : Inputs (Fin n)} {needed : Bool} {config : Fin n} {u : Unit}
    (h : (checkConfig (l := l) needed config).eval x = .ok u) : needed = true → ConfigOpen x config := by
  intro is
  unfold checkConfig at h
  change (if needed then _ else _ : Except _ Unit) = _ at h
  rw [ite_eq_left is] at h
  query_ok [keyEqConst, Query.size] at h
  obtain ⟨key, _, open_⟩ := h
  exact ⟨key, open_⟩

/-- `active_id` of a DLMM pool above a multiple of 70: what the program divides for the array and the place in it. -/
def dlmmShifted {n : Nat} (x : Inputs (Fin n)) (pool : Fin n) : UInt64 :=
  ((byteArrayReadU64 (x.acct pool).data 76 &&& 0xFFFFFFFF) ^^^ 0x80000000) + 12

/-- Where the active bin of a DLMM pool stands in its bin array. -/
def dlmmHere {n : Nat} (x : Inputs (Fin n)) (pool : Fin n) : UInt64 := 56 + dlmmShifted x pool % 70 * 144

/-- The word at byte `at_` of an account. -/
def wordAt {n : Nat} (x : Inputs (Fin n)) (account : Fin n) (at_ : UInt64) : UInt64 :=
  byteArrayReadU64 (x.acct account).data at_.toNat

/-- Whether a DLMM pool takes limit orders (`takesOrders`). -/
def dlmmOrders {n : Nat} (x : Inputs (Fin n)) (pool : Fin n) : Bool :=
  either (byteArrayRead (x.acct pool).data 35 == 2) (both (byteArrayRead (x.acct pool).data 35 == 0)
    (both (decide (byteArrayReadPubkey (x.acct pool).data 264 = ⟨0, 0, 0, 0⟩))
      (decide (byteArrayReadPubkey (x.acct pool).data 408 = ⟨0, 0, 0, 0⟩))))

/-- What the bin at `at_` of an array holds of the two tokens for a swap (`binSides`). -/
def sidesAt {n : Nat} (x : Inputs (Fin n)) (binArray : Fin n) (at_ : UInt64) (orders : Bool) : UInt64 × UInt64 :=
  let waiting := addUp (wordAt x binArray (at_ + 112)) (wordAt x binArray (at_ + 128))
  let side := byteArrayRead (x.acct binArray).data (at_ + 140).toNat
  (addUp (wordAt x binArray at_) (pick (both orders (side > 0)) waiting 0),
    addUp (wordAt x binArray (at_ + 8)) (pick (both orders (side == 0)) waiting 0))

theorem binSides_ok {n l : Nat} {x : Inputs (Fin n)} {binArray : Fin n} {at_ : UInt64} {orders : Bool}
    {v : UInt64 × UInt64} (h : (binSides (l := l) binArray at_ orders).eval x = .ok v) :
    v = sidesAt x binArray at_ orders := by
  unfold binSides at h
  query_ok [] at h
  exact h.symm

theorem takesOrders_ok {n l : Nat} {x : Inputs (Fin n)} {pool : Fin n} {v : Bool}
    (h : (takesOrders (l := l) pool).eval x = .ok v) : v = dlmmOrders x pool := by
  unfold takesOrders at h
  query_ok [pubkeyFieldEqConst] at h
  exact h.symm

/-- The account at `pool` is an enabled Meteora DLMM pool, and `binArray` is Meteora's array of this pool that holds its
active bin, which is not empty. `p` is the ratio of the price that the bin stores (`Concentrated.ratioOfBin`), with no
reserve figures and no LP count; the depth of a side is what the active bin and its neighbour in the array hold of it
(`sidesAt`, limit orders included). -/
structure DlmmIs {n : Nat} (x : Inputs (Fin n)) (pool binArray : Fin n) (p : PoolSeen) : Prop where
  owner : (x.acct pool).owner = Ids.METEORA_DLMM
  size : UInt64.ofNat (x.acct pool).data.size = 904
  discriminator : byteArrayReadU64 (x.acct pool).data 0 = Dlmm.discriminator
  enabled : byteArrayRead (x.acct pool).data 82 = 0
  arrayOwner : (x.acct binArray).owner = Ids.METEORA_DLMM
  arraySize : UInt64.ofNat (x.acct binArray).data.size = 10136
  arrayDiscriminator : byteArrayReadU64 (x.acct binArray).data 0 = Dlmm.arrayDiscriminator
  ofPool : byteArrayReadPubkey (x.acct binArray).data 24 = x.key pool
  index : byteArrayReadU64 (x.acct binArray).data 8 = dlmmShifted x pool / 70 - 30678338
  holds : (sidesAt x binArray (dlmmHere x pool) (dlmmOrders x pool)).1 |||
    (sidesAt x binArray (dlmmHere x pool) (dlmmOrders x pool)).2 ≠ 0
  seen : ∃ r, (Concentrated.ratioOfBin (wordAt x binArray (dlmmHere x pool + 24))
      (wordAt x binArray (dlmmHere x pool + 16))).eval = .ok r ∧
    p = ⟨r.first, r.second, 0, 0, 0, 0,
      addUp (sidesAt x binArray (dlmmHere x pool) (dlmmOrders x pool)).1
        (pick (dlmmShifted x pool % 70 < 69)
          (sidesAt x binArray (pick (dlmmShifted x pool % 70 < 69) (dlmmHere x pool + 144) (dlmmHere x pool))
            (dlmmOrders x pool)).1 0),
      addUp (sidesAt x binArray (dlmmHere x pool) (dlmmOrders x pool)).2
        (pick (dlmmShifted x pool % 70 > 0)
          (sidesAt x binArray (pick (dlmmShifted x pool % 70 > 0) (dlmmHere x pool - 144) (dlmmHere x pool))
            (dlmmOrders x pool)).2 0)⟩

theorem readDlmm_ok {n l : Nat} {x : Inputs (Fin n)} {pool binArray : Fin n} {p : PoolSeen}
    (h : (readDlmm (l := l) pool binArray).eval x = .ok p) : DlmmIs x pool binArray p := by
  unfold readDlmm at h
  query_ok [keyEqConst, Query.size] at h
  obtain ⟨o, s, d, enabled, ao, asize, ad, of, index, orders, ordered, here, sided, holds, r, priced, next, above,
    previous, below, rfl⟩ := h
  obtain rfl := takesOrders_ok ordered
  obtain rfl := binSides_ok sided
  obtain rfl := binSides_ok above
  obtain rfl := binSides_ok below
  exact ⟨o, s, d, enabled, ao, asize, ad, of, index, holds, r, priced, rfl⟩

/-- The pool of a leg and its accounts, as the venue of the leg says. -/
def LegIs {n : Nat} (x : Inputs (Fin n)) (venue : UInt64) (pool coinVault pcVault lpMint : Fin n) (time : UInt64)
    (p : PoolSeen) : Prop :=
  venue = Venue.raydiumV4 ∧ PoolIs x pool coinVault pcVault lpMint time p ∨
  venue = Venue.raydiumCpmm ∧ CpmmIs x pool coinVault pcVault lpMint time p ∨
  venue = Venue.whirlpool ∧ WhirlIs x pool coinVault pcVault p ∨
  venue = Venue.pumpSwap ∧ PumpIs x pool coinVault pcVault lpMint p ∨
  venue = Venue.meteoraDlmm ∧ DlmmIs x pool lpMint p ∨
  venue = Venue.raydiumClmm ∧ ClmmIs x pool coinVault pcVault time p ∨
  venue = Venue.meteoraDamm ∧ DammIs x pool coinVault pcVault p

theorem readVenue_ok {n l : Nat} {x : Inputs (Fin n)} {venue : UInt64} {pool coinVault pcVault lpMint : Fin n}
    {time : UInt64} {p : PoolSeen} (h : (readVenue (l := l) venue pool coinVault pcVault lpMint time).eval x = .ok p) :
    LegIs x venue pool coinVault pcVault lpMint time p := by
  change (if (venue == Venue.raydiumV4) then _ else if (venue == Venue.raydiumCpmm) then _
    else if (venue == Venue.pumpSwap) then _ else if (venue == Venue.meteoraDlmm) then _
    else if (venue == Venue.raydiumClmm) then _ else if (venue == Venue.meteoraDamm) then _
    else _ : Except _ PoolSeen) = _ at h
  split at h
  · next is => exact .inl ⟨eq_of_beq is, readPool_ok h⟩
  split at h
  · next is => exact .inr (.inl ⟨eq_of_beq is, readCpmm_ok h⟩)
  split at h
  · next is => exact .inr (.inr (.inr (.inl ⟨eq_of_beq is, readPump_ok h⟩)))
  split at h
  · next is => exact .inr (.inr (.inr (.inr (.inl ⟨eq_of_beq is, readDlmm_ok h⟩))))
  split at h
  · next is => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨eq_of_beq is, readClmm_ok h⟩)))))
  split at h
  · next is => exact .inr (.inr (.inr (.inr (.inr (.inr ⟨eq_of_beq is, readDamm_ok h⟩)))))
  · rw [Query.query_bind] at h
    obtain ⟨_, known, h⟩ := h
    exact .inr (.inr (.inl ⟨eq_of_beq (Query.check_ok.mp known), readWhirl_ok h⟩))

/-! ### `Refresh` and `RefreshHop` -/

/-- The data of account `i` before the call. -/
def dataOf {op : UInt8} {n : Nat} (d : Attempt entry op n) (i : Fin n) : ByteArray := (d.c.acctOrEmpty (d.key i)).data

theorem data_is {op : UInt8} {n : Nat} (d : Attempt entry op n) (i : Fin n) : (d.inputs.acct i).data = dataOf d i := rfl

/-- An account that passes `priceSpec` begins with the discriminator of a price account. -/
theorem marker_of {op : UInt8} {n : Nat} {d : Attempt entry op n} {i : Fin n}
    (sat : (priceSpec (n := n)).Sat d.inputs i) : byteArrayReadU64 (dataOf d i) 0 = priceDiscriminator := by
  have magic : (priceSpec (n := n)).magic = some (0, priceDiscriminator) := rfl
  have read := sat.magic 0 priceDiscriminator magic
  rw [data_is, UInt64.toNat_zero] at read
  exact read

/-- The flags of the kind of pool, and the exponent of the price, as they stand in the price account. -/
def flagsIn (s : State) : UInt64 := (s.state >>> 8) &&& 0xFF

/-- What an accepted `Refresh` was: a call for the price account of one pool, with the pool that this account names, and
`x` is what the program calculated from that pool. -/
structure Refreshed (d : Attempt entry 2 6) (p : PoolSeen) (x : Looked) (r : Price.Step) (most low high : UInt64) :
    Prop where
  changes : Accepted d (refreshHandler d.c.unixTimestamp) (stateOf (dataOf d 0), p) r
  marker : byteArrayReadU64 (dataOf d 0) 0 = priceDiscriminator
  kind : byteArrayRead (dataOf d 0) 8 = kindPool
  source : d.key 1 = byteArrayReadPubkey (dataOf d 0) 136
  pool : LegIs d.inputs (venueIn (byteArrayReadU64 (dataOf d 0) 232) Venue.first) 1 2 3 4 d.c.unixTimestamp p
  config : venueIn (byteArrayReadU64 (dataOf d 0) 232) Venue.first = Venue.pumpSwap → ConfigOpen d.inputs 5
  look : (lookPool p (flagsIn (stateOf (dataOf d 0))) (exponentIn (stateOf (dataOf d 0)))).eval = .ok x
  deep : deepPool p (flagsIn (stateOf (dataOf d 0))) (byteArrayReadU64 (dataOf d 0) 232) = true
  step : Looks (stateOf (dataOf d 0)) x d.c.slot d.c.unixTimestamp r most low high

theorem refresh_did (d : Attempt entry 2 6) (ok : d.ok) :
    ∃ p x r most low high, Refreshed d p x r most low high := by
  obtain ⟨⟨s, p⟩, r, a⟩ := refresh_accepted d ok
  have first : (0, priceSpec) ∈ (refreshHandler d.c.unixTimestamp).specs := List.Mem.head _
  have marker := marker_of (a.specs _ first)
  have read := a.read
  change (readRefresh d.c.unixTimestamp).eval d.inputs = _ at read
  unfold readRefresh at read
  rw [Query.query_bind] at read
  obtain ⟨_, kind, read⟩ := read
  query_ok [] at read
  obtain ⟨source, q, pool, t, _, state, same⟩ := read
  replace pool := readVenue_ok pool
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  obtain rfl := readState_ok state
  have computed := a.computed
  change ((lookPool q _ _).bind fun x => (Scalar.require _ _).bind fun _ =>
    step _ x d.c.slot d.c.unixTimestamp).eval = _ at computed
  obtain ⟨x, look, computed⟩ := Scalar.eval_ok_bind.mp computed
  obtain ⟨_, enough, stepped_⟩ := Scalar.eval_ok_bind.mp computed
  obtain ⟨most, low, high, looks⟩ := stepped stepped_
  exact ⟨q, x, r, most, low, high, a, marker, (kindIs_ok kind).2, source,
    pool, fun is => checkConfig_ok t (beq_iff_eq.mpr is), look, Scalar.eval_ok_require.mp enough, looks⟩

/-- What an accepted `RefreshHop` was: the same for the price account of two pools, with the two pools that it names. -/
structure HopRefreshed (d : Attempt entry 3 10) (p q : PoolSeen) (x : Looked) (r : Price.Step) (most low high : UInt64) :
    Prop where
  changes : Accepted d (refreshHopHandler d.c.unixTimestamp) (stateOf (dataOf d 0), p, q) r
  marker : byteArrayReadU64 (dataOf d 0) 0 = priceDiscriminator
  kind : byteArrayRead (dataOf d 0) 8 = kindHop
  source : d.key 1 = byteArrayReadPubkey (dataOf d 0) 136
  hopSource : d.key 5 = byteArrayReadPubkey (dataOf d 0) 168
  pool : LegIs d.inputs (venueIn (byteArrayReadU64 (dataOf d 0) 232) Venue.first) 1 2 3 4 d.c.unixTimestamp p
  hopPool : LegIs d.inputs (venueIn (byteArrayReadU64 (dataOf d 0) 232) Venue.second) 5 6 7 8 d.c.unixTimestamp q
  config : venueIn (byteArrayReadU64 (dataOf d 0) 232) Venue.first = Venue.pumpSwap ∨
    venueIn (byteArrayReadU64 (dataOf d 0) 232) Venue.second = Venue.pumpSwap → ConfigOpen d.inputs 9
  look : (lookHop p q (flagsIn (stateOf (dataOf d 0))) (exponentIn (stateOf (dataOf d 0)))).eval = .ok x
  deep : deepHop p q (flagsIn (stateOf (dataOf d 0))) (byteArrayReadU64 (dataOf d 0) 232) = true
  step : Looks (stateOf (dataOf d 0)) x d.c.slot d.c.unixTimestamp r most low high

theorem refreshHop_did (d : Attempt entry 3 10) (ok : d.ok) :
    ∃ p q x r most low high, HopRefreshed d p q x r most low high := by
  obtain ⟨⟨s, p, q⟩, r, a⟩ := refreshHop_accepted d ok
  have first : (0, priceSpec) ∈ (refreshHopHandler d.c.unixTimestamp).specs := List.Mem.head _
  have marker := marker_of (a.specs _ first)
  have read := a.read
  change (readRefreshHop d.c.unixTimestamp).eval d.inputs = _ at read
  unfold readRefreshHop at read
  rw [Query.query_bind] at read
  obtain ⟨_, kind, read⟩ := read
  query_ok [] at read
  obtain ⟨source, hopSource, p', pool, q', hopPool, t, _, state, same⟩ := read
  replace pool := readVenue_ok pool
  replace hopPool := readVenue_ok hopPool
  obtain ⟨rfl, both⟩ := Prod.mk.inj same
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj both
  obtain rfl := readState_ok state
  have computed := a.computed
  change ((lookHop p' q' _ _).bind fun x => (Scalar.require _ _).bind fun _ =>
    step _ x d.c.slot d.c.unixTimestamp).eval = _ at computed
  obtain ⟨x, look, computed⟩ := Scalar.eval_ok_bind.mp computed
  obtain ⟨_, enough, stepped_⟩ := Scalar.eval_ok_bind.mp computed
  obtain ⟨most, low, high, looks⟩ := stepped stepped_
  exact ⟨p', q', x, r, most, low, high, a, marker, (kindIs_ok kind).2, source,
    hopSource, pool, hopPool, fun is => checkConfig_ok t (by rw [either_is, Bool.or_eq_true, beq_iff_eq, beq_iff_eq]; exact is), look,
    Scalar.eval_ok_require.mp enough, looks⟩

/-! ### `RefreshPyth` -/

/-- What an accepted `RefreshPyth` was: a call for a Pyth price account, with the Pyth account that it names, of the
receiver program, fully verified and of the feed that the price account names. -/
structure PythRefreshed (d : Attempt entry 5 2) (s : PythSeen) (r : PythStep) : Prop where
  changes : Accepted d (refreshPythHandler d.c.unixTimestamp) s r
  marker : byteArrayReadU64 (dataOf d 0) 0 = priceDiscriminator
  kind : byteArrayRead (dataOf d 0) 8 = kindPyth
  source : d.key 1 = byteArrayReadPubkey (dataOf d 0) 136
  owner : (d.c.acctOrEmpty (d.key 1)).owner = Ids.PYTH_RECEIVER
  update : byteArrayReadU64 (dataOf d 1) 0 = priceDiscriminator
  level : byteArrayRead (dataOf d 1) 40 = 1
  feed : byteArrayReadPubkey (dataOf d 1) 41 = byteArrayReadPubkey (dataOf d 0) 168
  seen : s = ⟨byteArrayReadU64 (dataOf d 1) 73, byteArrayReadU64 (dataOf d 1) 81, byteArrayReadU64 (dataOf d 1) 93,
    byteArrayReadU64 (dataOf d 1) 125, byteArrayReadU32 (dataOf d 1) 89, byteArrayReadU64 (dataOf d 0) 232,
    byteArrayReadU64 (dataOf d 0) 109, byteArrayReadU64 (dataOf d 0) 117, byteArrayReadU64 (dataOf d 0) 93⟩
  step : (pythStep s d.c.slot d.c.unixTimestamp).eval = .ok r

theorem refreshPyth_did (d : Attempt entry 5 2) (ok : d.ok) : ∃ s r, PythRefreshed d s r := by
  obtain ⟨s, r, a⟩ := refreshPyth_accepted d ok
  have first : (0, priceSpec) ∈ (refreshPythHandler d.c.unixTimestamp).specs := List.Mem.head _
  have marker := marker_of (a.specs _ first)
  have read := a.read
  change readRefreshPyth.eval d.inputs = _ at read
  unfold readRefreshPyth at read
  rw [Query.query_bind] at read
  obtain ⟨_, kind, read⟩ := read
  query_ok [checkPyth, keyEqConst] at read
  obtain ⟨source, ⟨owner, update, level, feed⟩, seen⟩ := read
  exact ⟨s, r, a, marker, (kindIs_ok kind).2, source, owner, update, level, feed,
    seen.symm, a.computed⟩

end PerpUpG0004.PriceSources
