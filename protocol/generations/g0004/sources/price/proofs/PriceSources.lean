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
  query_ok [keyEqConst, Query.size] at h
  rcases (by simpa [Ext.typeAt] using h :
      UInt64.ofNat (x.acct account).data.size = base ∨ _) with exact | ⟨⟨new, longer⟩, named⟩
  · exact .inl exact
  · exact .inr ⟨new, longer, by simpa [pick, longer] using named⟩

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
      (byteArrayReadU64 (x.acct pool).data 365) (byteArrayReadU64 (x.acct pool).data 405)⟩

theorem readCpmm_ok {n l : Nat} {x : Inputs (Fin n)} {pool coinVault pcVault lpMint : Fin n} {time : UInt64}
    {p : PoolSeen} (h : (readCpmm (l := l) pool coinVault pcVault lpMint time).eval x = .ok p) :
    CpmmIs x pool coinVault pcVault lpMint time p := by
  unfold readCpmm readLp at h
  query_ok [keyEqConst, Query.size] at h
  obtain ⟨h1, s1, d, ⟨st, op⟩, k1, k2, o1, o2, t1, t2, h3, h4, v1, v2, m1, m2, _, ⟨lk, lo, _, ls, rfl⟩, ⟨c1, c2⟩,
    same⟩ := h
  exact ⟨h1, s1, d, st, op, k1, k2, o1, o2, t1, t2, v1, v2, checkShape_ok h3, checkShape_ok h4, m1, m2, lk, lo, ls,
    c1, c2, same.symm⟩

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
  query_ok [keyEqConst, Query.size] at h
  obtain ⟨is, token, shape, state, of⟩ := h
  exact ⟨is, token, checkShape_ok shape, state, of⟩

/-- The account at `pool` is an Orca Whirlpool with active liquidity, and the two vaults are its own. `p` is the ratio
of its stored root (`Concentrated.ratioOfRoot`) with what the vaults hold less the protocol's fees. -/
structure WhirlIs {n : Nat} (x : Inputs (Fin n)) (pool vaultA vaultB : Fin n) (p : PoolSeen) : Prop where
  owner : (x.acct pool).owner = Ids.WHIRLPOOL
  size : UInt64.ofNat (x.acct pool).data.size = 653
  discriminator : byteArrayReadU64 (x.acct pool).data 0 = Whirl.discriminator
  liquidity : byteArrayReadU64 (x.acct pool).data 49 ||| byteArrayReadU64 (x.acct pool).data 57 ≠ 0
  a : VaultIs x pool vaultA 133 101
  b : VaultIs x pool vaultB 213 181
  seen : ∃ r, (Concentrated.ratioOfRoot (byteArrayReadU64 (x.acct pool).data 73)
      (byteArrayReadU64 (x.acct pool).data 65)).eval = .ok r ∧
    p = ⟨r.first, r.second, 0, 0,
      heldOf (byteArrayReadU64 (x.acct vaultA).data 64) (byteArrayReadU64 (x.acct pool).data 85),
      heldOf (byteArrayReadU64 (x.acct vaultB).data 64) (byteArrayReadU64 (x.acct pool).data 93)⟩

theorem readWhirl_ok {n l : Nat} {x : Inputs (Fin n)} {pool vaultA vaultB : Fin n} {p : PoolSeen}
    (h : (readWhirl (l := l) pool vaultA vaultB).eval x = .ok p) : WhirlIs x pool vaultA vaultB p := by
  unfold readWhirl at h
  query_ok [keyEqConst, Query.size] at h
  obtain ⟨o, s, d, liquid, a, b, price, priced, rfl⟩ := h
  exact ⟨o, s, d, liquid, checkVault_ok a, checkVault_ok b, price, priced, rfl⟩

/-- The pool of a leg and its accounts, as the venue of the leg says. -/
def LegIs {n : Nat} (x : Inputs (Fin n)) (venue : UInt64) (pool coinVault pcVault lpMint : Fin n) (time : UInt64)
    (p : PoolSeen) : Prop :=
  venue = Venue.raydiumV4 ∧ PoolIs x pool coinVault pcVault lpMint time p ∨
  venue = Venue.raydiumCpmm ∧ CpmmIs x pool coinVault pcVault lpMint time p ∨
  venue = Venue.whirlpool ∧ WhirlIs x pool coinVault pcVault p

theorem readVenue_ok {n l : Nat} {x : Inputs (Fin n)} {venue : UInt64} {pool coinVault pcVault lpMint : Fin n}
    {time : UInt64} {p : PoolSeen} (h : (readVenue (l := l) venue pool coinVault pcVault lpMint time).eval x = .ok p) :
    LegIs x venue pool coinVault pcVault lpMint time p := by
  change (if (venue == Venue.raydiumV4) then _ else if (venue == Venue.raydiumCpmm) then _ else _ :
    Except _ PoolSeen) = _ at h
  split at h
  · next is => exact .inl ⟨eq_of_beq is, readPool_ok h⟩
  split at h
  · next is => exact .inr (.inl ⟨eq_of_beq is, readCpmm_ok h⟩)
  · rw [Query.query_bind] at h
    obtain ⟨_, known, h⟩ := h
    exact .inr (.inr ⟨eq_of_beq (Query.check_ok.mp known), readWhirl_ok h⟩)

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
  look : (lookPool p (flagsIn (stateOf (dataOf d 0))) (exponentIn (stateOf (dataOf d 0)))).eval = .ok x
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
  obtain ⟨source, q, pool, t, state, same⟩ := read
  replace pool := readVenue_ok pool
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  obtain rfl := readState_ok state
  have computed := a.computed
  change ((lookPool q _ _).bind fun x => step _ x d.c.slot d.c.unixTimestamp).eval = _ at computed
  obtain ⟨x, look, stepped_⟩ := Scalar.eval_ok_bind.mp computed
  obtain ⟨most, low, high, looks⟩ := stepped stepped_
  exact ⟨q, x, r, most, low, high, a, marker, (kindIs_ok kind).2, source,
    pool, look, looks⟩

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
  look : (lookHop p q (flagsIn (stateOf (dataOf d 0))) (exponentIn (stateOf (dataOf d 0)))).eval = .ok x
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
  obtain ⟨source, hopSource, p', pool, q', hopPool, t, state, same⟩ := read
  replace pool := readVenue_ok pool
  replace hopPool := readVenue_ok hopPool
  obtain ⟨rfl, both⟩ := Prod.mk.inj same
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj both
  obtain rfl := readState_ok state
  have computed := a.computed
  change ((lookHop p' q' _ _).bind fun x => step _ x d.c.slot d.c.unixTimestamp).eval = _ at computed
  obtain ⟨x, look, stepped_⟩ := Scalar.eval_ok_bind.mp computed
  obtain ⟨most, low, high, looks⟩ := stepped stepped_
  exact ⟨p', q', x, r, most, low, high, a, marker, (kindIs_ok kind).2, source,
    hopSource, pool, hopPool, look, looks⟩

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
