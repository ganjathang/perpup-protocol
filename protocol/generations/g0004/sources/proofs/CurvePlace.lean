/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Where a curve record stands. `openCurve` computes the offer, the digest of the coin and the six terms in its data, and creates
  the record only at the canonical address of the offer and the epoch, and only where no account holds data. So an offer and an
  epoch have one place for a record, and it is filled once.
-/
import PerpUpG0004.CurvePhase
import PerpUpG0004.MarketUse

set_option autoImplicit false

namespace PerpUpG0004.CurvePlace

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Curve
open PerpUpG0004.AddressSearch (key_bytes search_found)
open PerpUpG0004.LpAccounts (role)
open PerpUpG0004.MarketUse (seeds past64 decoded_is far_bytes)

/-- `key` is the canonical address, under the program `program`, of the curve tag, the offer `offer` and the two bytes `epoch`. -/
def Place (program offer : Pubkey) (epoch : List UInt8) (key : Pubkey) : Prop :=
  ∃ bump, tryFindPda (seeds curveTag offer epoch) (pubkeyToBytes program) = some (pubkeyToBytes key, bump)

/-- **An offer and an epoch have at most one place for a curve record.** -/
theorem Place.one {program coin j k : Pubkey} {epoch : List UInt8} (a : Place program coin epoch j) (b : Place program coin epoch k) :
    j = k := by
  obtain ⟨x, a⟩ := a
  obtain ⟨y, b⟩ := b
  rw [a] at b
  simp only [Option.some.injEq, Prod.mk.injEq] at b
  exact pubkeyToBytes_injective b.1

theorem pack_tag (tag : UInt32) (index : UInt16) : (packIndex tag index).toUInt32 = tag := by
  unfold packIndex
  apply UInt32.toBitVec_inj.mp
  ext i h
  simp

theorem pack_index (tag : UInt32) (index : UInt16) : (packIndex tag index >>> 32).toUInt16 = index := by
  unfold packIndex
  apply UInt16.toBitVec_inj.mp
  ext i h
  simp [show 32 + i < 64 by omega, show ¬ 32 + i < 32 by omega, show i < 64 by omega, BitVec.getLsbD_eq_getElem h]

/-- The two bytes of a half word that is read at `q` and written at `p`. -/
theorem half_copied (s u : SvmState) (p q : UInt64) (k : p.toNat + 2 < 2 ^ 64) :
    (s.writeU16 p (u.readU16 q)).readBytes p 2 = u.readBytes q 2 := by
  have ne : p ≠ p + 1 := by
    intro e
    have := congrArg UInt64.toNat e
    rw [plus (show p.toNat + (1 : UInt64).toNat < 2 ^ 64 by simp; omega)] at this
    simp at this
  have low (a b : UInt8) : (a.toUInt16 ||| (b.toUInt16 <<< 8)).toUInt8 = a := by
    apply UInt8.toBitVec_inj.mp
    ext i h
    simp
  have high (a b : UInt8) : ((a.toUInt16 ||| (b.toUInt16 <<< 8)) >>> 8).toUInt8 = b := by
    apply UInt8.toBitVec_inj.mp
    ext i h
    simp [show 8 + i < 16 by omega, show i < 16 by omega, show i < 8 by omega]
  simp only [SvmState.readBytes, SvmState.writeU16, SvmState.readU16, SvmState.writeU8, SvmState.readU8, low, high]
  simp [ne]

theorem past16 (v : SvmState) (a q : UInt64) (w : UInt16) (lq : q.toNat + 8 ≤ 168) (fit : a.toNat + 184 < 2 ^ 64) :
    (v.writeU16 (a + 168) w).readU64 (a + q) = v.readU64 (a + q) := by
  have e : (a + 168).toNat = a.toNat + 168 := plus (by simp; omega)
  have f : (a + q).toNat = a.toNat + q.toNat := plus (by omega)
  exact (CurveHandlers.wrote16 v (p := a + 168) (v := w) (by omega)).r64 (.inl (by omega)) (by omega)

/-- The block of a search with a tag, the key at `key` and the half word `index`. -/
def block (w : SvmState) (p : UInt64) (tag : UInt32) (key : UInt64) (index : UInt16) : SvmState :=
  (((((((w.writeU32 p tag).writeU64 (p + 16) p).writeU64 (p + 24) 4).writeU64 (p + 32) key).writeU64 (p + 40) 32).writeU16
    (p + 168) index).writeU64 (p + 48) (p + 168)).writeU64 (p + 56) 2

theorem block_wrote (w : SvmState) (p : UInt64) (tag : UInt32) (key : UInt64) (index : UInt16) (fit : p.toNat + 184 < 2 ^ 64) :
    Wrote p.toNat 184 w (block w p tag key index) := by
  have half {y : SvmState} : Wrote p.toNat 184 y (y.writeU16 (p + 168) index) := by
    have e : (p + 168).toNat = p.toNat + 168 := plus (by simp; omega)
    exact (CurveHandlers.wrote16 y (p := p + 168) (by omega)).wide (by omega) (by omega)
  exact ((((((((wrote32 w (p := p) (v := tag) (by omega)).wide (by omega) (by omega)).also (in64 (o := 16) (by decide) fit)).also
    (in64 (o := 24) (by decide) fit)).also (in64 (o := 32) (by decide) fit)).also (in64 (o := 40) (by decide) fit)).also half).also
    (in64 (o := 48) (by decide) fit)).also (in64 (o := 56) (by decide) fit)

/-- What a successful search over the block finds is the canonical address of its seeds. -/
theorem searched {w t : SvmState} {p key program : UInt64} {tag : UInt32} {index : UInt16}
    (h : sysTryFindProgramAddress (p + 16) 3 program (p + 128) (p + 160) (block w p tag key index) = .ok 0 t)
    (fit : p.toNat + 184 < 2 ^ 64) (nk : p.toNat + 184 ≤ key.toNat ∧ key.toNat + 32 ≤ 2 ^ 64)
    (ng : p.toNat + 184 ≤ program.toNat ∧ program.toNat + 32 ≤ 2 ^ 64) :
    ∃ bump, tryFindPda (seeds tag (readPubkey w key) ((w.writeU16 (p + 168) index).readBytes (p + 168) 2))
      (pubkeyToBytes (readPubkey w program)) = some (pubkeyToBytes (readPubkey t (p + 128)), bump) := by
  have at_ (o : UInt64) (l : o.toNat ≤ 184) : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  have o16 := at_ 16 (by decide); have o24 := at_ 24 (by decide); have o32 := at_ 32 (by decide)
  have o40 := at_ 40 (by decide); have o48 := at_ 48 (by decide); have o56 := at_ 56 (by decide)
  have o168 := at_ 168 (by decide); have o128 := at_ 128 (by decide)
  simp only [UInt64.reduceToNat] at o16 o24 o32 o40 o48 o56 o168 o128
  have w0 : Wrote p.toNat 4 w (w.writeU32 p tag) := wrote32 w (by omega)
  have mid {o v : UInt64} {y : SvmState} (l : 16 ≤ o.toNat) (l' : o.toNat + 8 ≤ 64) :
      Wrote (p.toNat + 16) 48 y (y.writeU64 (p + o) v) := by
    have e := at_ o (by omega)
    exact (wrote64 y (p := p + o) (v := v) (by omega)).wide (by omega) (by omega)
  let y4 := (((((w.writeU32 p tag).writeU64 (p + 16) p).writeU64 (p + 24) 4).writeU64 (p + 32) key).writeU64 (p + 40) 32)
  have w4 : Wrote (p.toNat + 16) 48 (w.writeU32 p tag) y4 :=
    (((mid (by decide) (by decide)).also (mid (by decide) (by decide))).also (mid (by decide) (by decide))).also
      (mid (by decide) (by decide))
  have w5 : Wrote (p.toNat + 168) 2 y4 (y4.writeU16 (p + 168) index) := by
    rw [← o168]; exact CurveHandlers.wrote16 y4 (by omega)
  have w6 : Wrote (p.toNat + 16) 48 (y4.writeU16 (p + 168) index) (block w p tag key index) :=
    (mid (by decide) (by decide)).also (mid (by decide) (by decide))
  have far {x : UInt64} (n : p.toNat + 184 ≤ x.toNat ∧ x.toNat + 32 ≤ 2 ^ 64) :
      (block w p tag key index).readBytes x 32 = w.readBytes x 32 :=
    (far_bytes w6 n.2 (.inr (by omega))).trans ((far_bytes w5 n.2 (.inr (by omega))).trans
      ((far_bytes w4 n.2 (.inr (by omega))).trans (far_bytes w0 n.2 (.inr (by omega)))))
  have words : let z := block w p tag key index
      z.readU64 (p + 16) = p ∧ z.readU64 (p + 24) = 4 ∧ z.readU64 (p + 32) = key ∧ z.readU64 (p + 40) = 32 ∧
      z.readU64 (p + 48) = p + 168 ∧ z.readU64 (p + 56) = 2 := by
    intro z
    dsimp only [z, block]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := first | decide | exact fit) only [past64, past16, SvmState.readU64_writeU64_same]
  have tagged : (block w p tag key index).readBytes p 4 = u32ToLeBytes tag := by
    rw [far_bytes w6 (by omega) (.inl (by omega)), far_bytes w5 (by omega) (.inl (by omega)),
      far_bytes w4 (by omega) (.inl (by omega)), SvmState.readBytes_eq_memReadBytes, memReadBytes_4_eq_u32ToLeBytes]
    exact congrArg u32ToLeBytes (readU32_writeU32_same w p tag)
  have half (y y' : SvmState) : (y.writeU16 (p + 168) index).readBytes (p + 168) 2 =
      (y'.writeU16 (p + 168) index).readBytes (p + 168) 2 := by
    simp [SvmState.readBytes, SvmState.writeU16, SvmState.writeU8, SvmState.readU8]
  have last : (block w p tag key index).readBytes (p + 168) 2 = (w.writeU16 (p + 168) index).readBytes (p + 168) 2 :=
    (far_bytes w6 (by omega) (.inr (by omega))).trans (half y4 w)
  obtain ⟨b, found, bump, dec, pda, result⟩ := search_found h
  have msg := decoded_is _ dec
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := words
  simp only [show (3 : UInt64).toNat = 3 from rfl, SvmState.readSliceVec, UInt64.add_assoc, UInt64.reduceAdd, s0, s1, s2, s3,
    s4, s5, UInt64.reduceToNat] at msg
  rw [tagged, far nk, last, key_bytes, List.append_nil] at msg
  obtain ⟨-, -, -, len32, -⟩ := tryFindPda_some_spec _ _ pda
  have there : t.readBytes (p + 128) 32 = found := by
    rw [result, ← len32]
    exact SvmState.readBytes_writeBytes_same _ _ _ (by omega)
  rw [far ng, key_bytes, msg] at pda
  refine ⟨bump, ?_⟩
  rw [← key_bytes t, there]
  exact pda

instance (arr data : UInt64) : Reads (openAccounts arr data) := by
  only_reads [openAccounts, Curve.requireToken, Curve.requireSystem, Curve.requireSigner, Curve.requireWritable, Curve.requireQuote,
    Curve.requireKey, registerKey, tokenKey, systemKey, quoteKey, Curve.keyAt]
instance (a : UInt64) : Reads (openMint a) := by only_reads [openMint, quoteKey]
instance (a : UInt64) : Reads (absent a) := by only_reads [absent, systemKey]

instance (a : UInt64) : Reads (openingTerms a) := by only_reads [openingTerms]
instance (e : UInt64) : Reads (Policy.recordDiff e) := by only_reads [Policy.recordDiff]

/-! ### The price account -/

/-- The account at `a` in the state `s` is a finished record of the price program at the address that the data at `data` name,
    and it prices the coin that they name. -/
structure Finished (s : SvmState) (a data : UInt64) : Prop where
  key : readPubkey s (a + 8) = readPubkey s (data + 72)
  owner : readPubkey s (a + 40) = ⟨SOURCE_PROGRAM_0, SOURCE_PROGRAM_1, SOURCE_PROGRAM_2, SOURCE_PROGRAM_3⟩
  size : s.readU64 (a + 80) = sourceSize
  form : Policy.recordDiff (a + 88) s = .ok 0 s
  coin : readPubkey s (a + 88 + sourceCoin) = readPubkey s (data + 1)

theorem source_checked {a data : UInt64} {u : Unit} {s t : SvmState} (h : openSource a data s = .ok u t) :
    Finished s a data ∧ t = s := by
  unfold openSource at h
  obtain ⟨_, s1, k, h1⟩ := bind_ok.mp h
  obtain ⟨key, same⟩ := LpSteps.key_ok.mp k
  obtain rfl := same.symm
  obtain ⟨_, s2, own, h2⟩ := bind_ok.mp h1
  obtain ⟨o, same⟩ := LpSteps.is_ok.mp own
  obtain rfl := same.symm
  obtain ⟨_, s3, q, h3⟩ := bind_ok.mp h2
  obtain ⟨yes, same⟩ := require_ok.mp q
  obtain rfl := same.symm
  obtain ⟨_, s4, len, h4⟩ := bind_ok.mp h3
  obtain ⟨l, same⟩ := len_ok.mp len
  obtain rfl := same.symm
  obtain ⟨_, s5, sized, h5⟩ := bind_ok.mp h4
  obtain ⟨is, same⟩ := require_ok.mp sized
  obtain rfl := same.symm
  obtain ⟨d, s6, form, h6⟩ := bind_ok.mp h5
  obtain rfl := (reads form).symm
  obtain ⟨_, s7, zero, h7⟩ := bind_ok.mp h6
  obtain ⟨z, same⟩ := require_ok.mp zero
  obtain rfl := same.symm
  obtain ⟨coin, same⟩ := LpSteps.equal_ok.mp h7
  have z : d = 0 := by simpa using z
  subst z
  rw [o] at yes
  rw [l] at is
  exact ⟨⟨key, of_decide_eq_true yes, eq_of_beq is, form, coin⟩, same⟩

instance (a data : UInt64) : Reads (openSource a data) := ⟨fun _ _ _ h => (source_checked h).2⟩

/-! ### The offer -/

/-- The two bytes of a half word. -/
def half (v : UInt16) : List UInt8 := [v.toUInt8, (v >>> 8).toUInt8]

theorem half_bytes (s : SvmState) (p : UInt64) : s.readBytes p 2 = half (s.readU16 p) := by
  have low (a b : UInt8) : (a.toUInt16 ||| (b.toUInt16 <<< 8)).toUInt8 = a := by
    apply UInt8.toBitVec_inj.mp
    ext i h
    simp
  have high (a b : UInt8) : ((a.toUInt16 ||| (b.toUInt16 <<< 8)) >>> 8).toUInt8 = b := by
    apply UInt8.toBitVec_inj.mp
    ext i h
    simp [show 8 + i < 16 by omega, show i < 16 by omega, show i < 8 by omega]
  simp only [half, SvmState.readBytes, SvmState.readU16, SvmState.readU8, low, high]

theorem uses16 {k : Nat} {p : UInt64} {s t : SvmState} (us : Uses k s t) (l : s.stackSp.toNat ≤ p.toNat) (w : p.toNat + 2 < 2 ^ 64) :
    t.readU16 p = s.readU16 p := by
  have e : (p + 1).toNat = p.toNat + 1 := plus (by simp; omega)
  simp only [SvmState.readU16, us.mem p l, us.mem (p + 1) (by omega)]

/-- The 86 bytes of an offer: the mark, the coin, the target, the two fees in basis points, the leverage, the price account and
    the kind. -/
def offerText (coin : Pubkey) (target : UInt64) (fee trading : UInt16) (leverage : UInt8) (price : Pubkey) (kind : UInt8) : List UInt8 :=
  u64ToLeBytes offerDomain ++ (pubkeyToBytes coin ++ (u64ToLeBytes target ++ (half fee ++ (half trading ++ (leverage :: (pubkeyToBytes price ++ [kind]))))))

/-- `offer` is the digest of a coin and six terms. -/
def Offered (coin : Pubkey) (target : UInt64) (fee trading : UInt16) (leverage : UInt8) (price : Pubkey) (kind : UInt8) (offer : Pubkey) : Prop :=
  pubkeyToBytes offer = Sha256.hash (offerText coin target fee trading leverage price kind)

theorem Offered.one {coin j k : Pubkey} {target : UInt64} {fee trading : UInt16} {leverage : UInt8} {price : Pubkey} {kind : UInt8} (a : Offered coin target fee trading leverage price kind j)
    (b : Offered coin target fee trading leverage price kind k) : j = k := pubkeyToBytes_injective (a.trans b.symm)

/-- The last 46 bytes of the data of an opening. -/
theorem terms_bytes (s : SvmState) (p : UInt64) :
    s.readBytes p 46 = u64ToLeBytes (s.readU64 p) ++ (half (s.readU16 (p + 8)) ++ (half (s.readU16 (p + 10)) ++
      (s.readU8 (p + 12) :: (pubkeyToBytes (readPubkey s (p + 13)) ++ [s.readU8 (p + 45)])))) := by
  rw [← MarketUse.number_bytes, ← half_bytes, ← half_bytes, ← key_bytes]
  simp [SvmState.readBytes, UInt64.add_assoc]

/-- **What `offerOf` leaves at `out`** is the digest of the coin and the terms in the data, and it writes nothing else but new
    stack. -/
theorem offer_made {data out : UInt64} {u : Unit} {s t : SvmState} (h : offerOf data out s = .ok u t) (room : 56 ≤ s.stackSp.toNat)
    (nd : Near s data) (no : s.stackSp.toNat ≤ out.toNat ∧ out.toNat + 32 ≤ 2 ^ 63) :
    Offered (readPubkey s (data + 1)) (s.readU64 (data + 59)) (s.readU16 (data + 67)) (s.readU16 (data + 69)) (s.readU8 (data + 71)) (readPubkey s (data + 72)) (s.readU8 (data + 104)) (readPubkey t out) ∧
      (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → (x.toNat < out.toNat ∨ out.toNat + 32 ≤ x.toNat) → t.mem x = s.mem x) ∧
      t.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ t.stackSp.toNat + 56 ∧ t.cpiTrace = s.cpiTrace := by
  have d1 := nd.1; have d2 := nd.2
  have n1 : (data + 1).toNat = data.toNat + 1 := plus (by simp; omega)
  have n59 : (data + 59).toNat = data.toNat + 59 := plus (by simp; omega)
  unfold offerOf at h
  obtain ⟨a, w, al, h1⟩ := bind_ok.mp h
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) room
  rw [show (56 : UInt64).toNat = 56 from rfl] at e us
  steps [Curve.part] at h1
  obtain ⟨r, w2, sha, zero, rfl⟩ := h1
  simp only [UInt64.reduceMul, UInt64.add_assoc, UInt64.reduceAdd] at sha
  have fit : a.toNat + 56 < 2 ^ 64 := by omega
  have e8 : (a + 8).toNat = a.toNat + 8 := plus (by simp; omega)
  have put {o v : UInt64} {z : SvmState} (l : 8 ≤ o.toNat) (l' : o.toNat + 8 ≤ 56) :
      Wrote (a.toNat + 8) 48 z (z.writeU64 (a + o) v) := by
    have e : (a + o).toNat = a.toNat + o.toNat := plus (by omega)
    exact (wrote64 z (p := a + o) (v := v) (by omega)).wide (by omega) (by omega)
  have first : Wrote a.toNat 8 w (w.writeU64 a offerDomain) := wrote64 w (by omega)
  have upper : Wrote (a.toNat + 8) 48 (w.writeU64 a offerDomain) ((((((((w.writeU64 a offerDomain).writeU64 (a + 8) a).writeU64
      (a + 16) 8).writeU64 (a + 24) (data + 1)).writeU64 (a + 32) 32).writeU64 (a + 40) (data + 59)).writeU64 (a + 48) 46)) :=
    (((((put (by decide) (by decide)).also (put (by decide) (by decide))).also (put (by decide) (by decide))).also
      (put (by decide) (by decide))).also (put (by decide) (by decide))).also (put (by decide) (by decide))
  have msg : ((((((((w.writeU64 a offerDomain).writeU64 (a + 8) a).writeU64 (a + 16) 8).writeU64 (a + 24) (data + 1)).writeU64
      (a + 32) 32).writeU64 (a + 40) (data + 59)).writeU64 (a + 48) 46)).readSliceVec (a + 8) 3 =
      offerText (readPubkey s (data + 1)) (s.readU64 (data + 59)) (s.readU16 (data + 67)) (s.readU16 (data + 69)) (s.readU8 (data + 71)) (readPubkey s (data + 72)) (s.readU8 (data + 104)) := by
    have words : let z := ((((((((w.writeU64 a offerDomain).writeU64 (a + 8) a).writeU64 (a + 16) 8).writeU64 (a + 24)
        (data + 1)).writeU64 (a + 32) 32).writeU64 (a + 40) (data + 59)).writeU64 (a + 48) 46))
        z.readU64 (a + 8) = a ∧ z.readU64 (a + 16) = 8 ∧ z.readU64 (a + 24) = data + 1 ∧ z.readU64 (a + 32) = 32 ∧
        z.readU64 (a + 40) = data + 59 ∧ z.readU64 (a + 48) = 46 := by
      intro z
      dsimp only [z]
      have o (k : UInt64) (l : k.toNat ≤ 48) : (a + k).toNat = a.toNat + k.toNat := plus (by omega)
      have o8 := o 8 (by decide); have o16 := o 16 (by decide); have o24 := o 24 (by decide); have o32 := o 32 (by decide)
      have o40 := o 40 (by decide); have o48 := o 48 (by decide)
      simp only [UInt64.reduceToNat] at o8 o16 o24 o32 o40 o48
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (repeat rw [(wrote64 _ (by omega)).r64 (.inl (by omega)) (by omega)]) <;> exact SvmState.readU64_writeU64_same _ _ _
    obtain ⟨s0, s1, s2, s3, s4, s5⟩ := words
    have far {x : UInt64} {n : Nat} (l : s.stackSp.toNat ≤ x.toNat) (l' : x.toNat + n ≤ 2 ^ 64) :
        ((((((((w.writeU64 a offerDomain).writeU64 (a + 8) a).writeU64 (a + 16) 8).writeU64 (a + 24) (data + 1)).writeU64
          (a + 32) 32).writeU64 (a + 40) (data + 59)).writeU64 (a + 48) 46)).readBytes x n = s.readBytes x n :=
      (far_bytes upper l' (.inr (by omega))).trans ((far_bytes first l' (.inr (by omega))).trans (MarketUse.uses_bytes us l l'))
    simp only [SvmState.readSliceVec, UInt64.add_assoc, UInt64.reduceAdd, s0, s1, s2, s3, s4, s5, UInt64.reduceToNat]
    rw [far_bytes upper (by omega) (.inl (by omega)), far (by omega) (by omega), far (by omega) (by omega),
      MarketUse.number_bytes, SvmState.readU64_writeU64_same, key_bytes, terms_bytes]
    simp only [offerText, UInt64.add_assoc, UInt64.reduceAdd, List.append_nil]
  have out' := (first.wide (a := a.toNat) (n := 56) (by omega) (by omega)).also (upper.wide (by omega) (by omega))
  generalize ((((((((w.writeU64 a offerDomain).writeU64 (a + 8) a).writeU64 (a + 16) 8).writeU64 (a + 24) (data + 1)).writeU64
      (a + 32) 32).writeU64 (a + 40) (data + 59)).writeU64 (a + 48) 46)) = z at sha msg out'
  have spec := sysSha256_spec (a + 8) 3 out z
  have sp : z.stackSp = t.stackSp := (sha_wrote sha (by omega)).sp.symm
  have ct := (sha_wrote sha (by omega)).calls
  have ne (x : UInt64) (l : 0 < x.toNat) : x ≠ 0 := fun q => by rw [q] at l; exact absurd l (by decide)
  have aligned : (a + 8).toNat % 8 = 0 := Classical.byContradiction fun bad => by
    rw [spec.1 (.inr (.inl ⟨by decide, .inr bad⟩))] at sha
    cases sha
  have full : z.hasNullSlice (a + 8) (3 : UInt64).toNat = false := by
    cases q : z.hasNullSlice (a + 8) (3 : UInt64).toNat with
    | false => rfl
    | true => rw [spec.1 (.inr (.inr (.inr q)))] at sha; cases sha
  by_cases o0 : out = 0
  · rw [spec.1 (.inl o0)] at sha; cases sha
  obtain ⟨s', ok, digest, frame⟩ := spec.2 o0 (.inr ⟨ne _ (by omega), aligned⟩) (by decide) full (by omega)
  rw [ok] at sha
  obtain ⟨-, rfl⟩ : (0 : UInt64) = r ∧ s' = t := by simpa using sha
  rw [show (3 : UInt64).toNat = 3 from rfl, msg, key_bytes] at digest
  have r' := us.room; have l' := us.low
  have sp' : s'.stackSp.toNat = w.stackSp.toNat := by rw [← sp, out'.sp]
  exact ⟨digest, fun x l1 l2 => (frame x l2).trans ((out'.mem x (.inr (by omega))).trans (us.mem x l1)), by omega, by omega,
    ct.trans (out'.calls.trans us.calls)⟩

/-- The check of an address with a tag and an index, on new stack. -/
theorem indexed_place {new target key program err : UInt64} {bump : UInt8} {index : UInt16} {tag : UInt32} {s t : SvmState}
    (h : checkIndexed new key target (packIndex tag index) err s = .ok bump t) (room : 184 ≤ s.stackSp.toNat)
    (above : s.stackSp.toNat ≤ new.toNat) (fit : new.toNat + 64 < 2 ^ 63)
    (ep : s.readU64 (new + New.program) = program)
    (nk : s.stackSp.toNat ≤ key.toNat ∧ key.toNat + 32 ≤ 2 ^ 64) (ng : s.stackSp.toNat ≤ program.toNat ∧ program.toNat + 32 ≤ 2 ^ 64)
    (nt : Near s target) :
    s.readU64 (target + 80) = 0 ∧ ∃ (b : UInt64) (v : SvmState), (∃ bump, tryFindPda (seeds tag (readPubkey s key)
      ((v.writeU16 b index).readBytes b 2)) (pubkeyToBytes (readPubkey s program)) =
        some (pubkeyToBytes (readPubkey s (target + 8)), bump)) ∧ b.toNat + 2 < 2 ^ 64 := by
  unfold checkIndexed at h
  rw [pack_tag, pack_index] at h
  obtain ⟨p, s1, al, h1⟩ := bind_ok.mp h
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) room
  rw [show Curve.seedBlock.toNat = 184 from rfl] at e us
  steps [seedKey, seedIndex, Curve.part, Curve.findSeeds, Curve.absent, systemKey, GraduationMoney.store16_ok, LpSteps.is_ok] at h1
  obtain ⟨y, w, ⟨rc, w', search, zero, same, -, rfl⟩, held, w2, ⟨_, _, own, rfl, rfl⟩, yes, -⟩ := h1
  have h1 := nt.1; have h2 := nt.2
  simp only [UInt64.reduceMul, UInt64.add_assoc p, UInt64.reduceAdd] at search
  have wrote := block_wrote s1 p tag key index (by omega)
  change sysTryFindProgramAddress (p + 16) 3 ((block s1 p tag key index).readU64 (new + New.program))
    (p + 128) (p + 160) (block s1 p tag key index) = _ at search
  have ow : (new + New.program).toNat = new.toNat + 24 := plus (show new.toNat + 24 < _ by omega)
  rw [wrote.r64 (.inr (by omega)) (by omega), us.r64 (by omega) (by omega), ep] at search
  rw [eq_of_beq zero] at search
  obtain ⟨b, found⟩ := searched search (by omega) (by omega) (by omega)
  have after := (find_wrote (m := 184) search (by decide) (by omega))
  have all : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → w.mem x = s.mem x := fun x l =>
    (after.mem x (.inr (by omega))).trans ((wrote.mem x (.inr (by omega))).trans (us.mem x l))
  have o8 : (target + 8).toNat = target.toNat + 8 := plus (by simp; omega)
  have o80 : (target + 80).toNat = target.toNat + 80 := plus (by simp; omega)
  have name : readPubkey w (target + 8) = readPubkey s (target + 8) := key_same (by omega) fun x l _ => all x (by omega)
  have len : w.readU64 (target + 80) = s.readU64 (target + 80) := read64_same (by omega) fun x l _ => all x (by omega)
  have eq : readPubkey w (target + 8) = readPubkey w (p + 128) := of_decide_eq_true same
  rw [← eq, name, us.key (by omega) (by omega), us.key (by omega) (by omega)] at found
  have o168 : (p + 168).toNat = p.toNat + 168 := plus (by simp; omega)
  exact ⟨by rw [← len]; exact eq_of_beq ((Bool.and_eq_true _ _).mp yes).1, p + 168, s1, ⟨b, found⟩, by omega⟩

/-- The offer at `new` in the block, and nothing else changed above it, before the accounts are created. -/
theorem open_offer {data new : UInt64} {u : Unit} {k : Nat} {s v t : SvmState} (us : Uses k s v) (h : offerOf data (new + New.offer) v = .ok u t)
    (room : 56 ≤ v.stackSp.toNat) (nd : Near s data) (at_ : new.toNat = v.stackSp.toNat) (fit : new.toNat + 96 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) :
    Offered (readPubkey s (data + 1)) (s.readU64 (data + 59)) (s.readU16 (data + 67)) (s.readU16 (data + 69)) (s.readU8 (data + 71)) (readPubkey s (data + 72)) (s.readU8 (data + 104))
      (readPubkey t (new + New.offer)) ∧ Uses (k + 56) s t ∧ t.stackSp.toNat ≤ new.toNat := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have d1 := nd.1; have d2 := nd.2
  have l := us.low; have r := us.room
  have eo : (new + New.offer).toNat = new.toNat + 64 := plus (show new.toNat + 64 < _ by omega)
  have a1 : (data + 1).toNat = data.toNat + 1 := plus (by simp; omega)
  have a59 : (data + 59).toNat = data.toNat + 59 := plus (by simp; omega)
  have a67 : (data + 67).toNat = data.toNat + 67 := plus (by simp; omega)
  have a69 : (data + 69).toNat = data.toNat + 69 := plus (by simp; omega)
  have a71 : (data + 71).toNat = data.toNat + 71 := plus (by simp; omega)
  have a72 : (data + 72).toNat = data.toNat + 72 := plus (by simp; omega)
  have a104 : (data + 104).toNat = data.toNat + 104 := plus (by simp; omega)
  have made := offer_made h room ⟨by omega, d2⟩ (by omega)
  obtain ⟨o, m, low, high, calls⟩ := made
  rw [us.key (by omega) (by omega), us.r64 (by omega) (by omega), uses16 us (by omega) (by omega), uses16 us (by omega) (by omega),
    show v.readU8 (data + 71) = s.readU8 (data + 71) from us.mem _ (by omega), us.key (by omega) (by omega),
    show v.readU8 (data + 104) = s.readU8 (data + 104) from us.mem _ (by omega)] at o
  exact ⟨o, ⟨fun x h => (m x (by omega) (.inr (by omega))).trans (us.mem x h), by omega, by omega, calls.trans us.calls⟩, by omega⟩

/-- **An accepted `openCurve` found a finished record of the price program for the coin** at account 13, at the address that
    its data name. -/
theorem open_source {arr data program : UInt64} {u : Unit} {s t : SvmState} (h : openCurve arr data program s = .ok u t) :
    Finished s (s.readU64 (arr + 8 * 13)) data := by
  unfold openCurve at h
  obtain ⟨_, s1, q1, h1⟩ := bind_ok.mp h
  rw [reads q1] at h1
  obtain ⟨_, s2, q2, h2⟩ := bind_ok.mp h1
  rw [reads q2] at h2
  obtain ⟨_, s3, q3, h3⟩ := bind_ok.mp h2
  rw [reads q3] at h3
  obtain ⟨_, s4, q4, h4⟩ := bind_ok.mp h3
  rw [reads q4] at h4
  obtain ⟨_, s5, q5, h5⟩ := bind_ok.mp h4
  obtain ⟨e, same⟩ := LpSteps.acc_ok.mp q5
  obtain rfl := same.symm
  obtain ⟨_, s6, q6, -⟩ := bind_ok.mp h5
  obtain rfl := e.symm
  exact (source_checked q6).1

/-- **An accepted `openCurve` found nothing at account 1, and account 1 stands at the canonical address** of the offer that
    its data make and of the epoch that they name. -/
theorem open_place {arr data program : UInt64} {n : Nat} {u : Unit} {s t : SvmState} (h : openCurve arr data program s = .ok u t)
    (inp : Input s arr n) (big : 11 < n) (room : 1000 ≤ s.stackSp.toNat) (nd : Near s data) (ng : Near s program) :
    s.readU64 (s.readU64 (arr + 8 * 1) + 80) = 0 ∧
      ∃ offer, Offered (readPubkey s (data + 1)) (s.readU64 (data + 59)) (s.readU16 (data + 67)) (s.readU16 (data + 69)) (s.readU8 (data + 71)) (readPubkey s (data + 72)) (s.readU8 (data + 104)) offer ∧
        Place (readPubkey s program) offer (s.readBytes (data + 33) 2) (readPubkey s (s.readU64 (arr + 8 * 1) + 8)) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have l0 := inp.low; have h0 := inp.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  unfold openCurve at h
  obtain ⟨_, s1, q1, h1⟩ := bind_ok.mp h
  rw [reads q1] at h1
  obtain ⟨_, s2, q2, h2⟩ := bind_ok.mp h1
  rw [reads q2] at h2
  obtain ⟨_, s3, q3, h3⟩ := bind_ok.mp h2
  rw [reads q3] at h3
  obtain ⟨_, s4, q4, h4⟩ := bind_ok.mp h3
  rw [reads q4] at h4
  obtain ⟨_, s8, q8, h8⟩ := bind_ok.mp h4
  rw [reads q8] at h8
  obtain ⟨_, s9, q9, h9⟩ := bind_ok.mp h8
  rw [reads q9] at h9
  obtain ⟨new, s5, al, h5⟩ := bind_ok.mp h9
  have n96 : New.block.toNat = 96 := rfl
  obtain ⟨e5, sp5, u5⟩ := alloc_ok (n := New.block) al (by decide) (by omega)
  rw [n96] at e5 u5
  have r5 := u5.room; have l5 := u5.low
  have n5 := congrArg UInt64.toNat sp5
  obtain ⟨_, s6, q5, h6⟩ := bind_ok.mp h5
  obtain ⟨offered, u6, n6⟩ := open_offer u5 q5 (by omega) nd n5.symm (by omega) top
  have r6 := u6.room; have l6 := u6.low
  obtain ⟨_, s7, q7, -⟩ := bind_ok.mp h6
  clear h h1 h2 h3 h4 h5 h6 h8 h9 q1 q2 q3 q4 q5 q8 q9
  unfold openPrepare at q7
  obtain ⟨_, y0, k0, p0⟩ := bind_ok.mp q7
  obtain ⟨rfl, q⟩ := LpSteps.acc_ok.mp k0
  obtain rfl := q.symm
  obtain ⟨_, y1, k1, p1⟩ := bind_ok.mp p0
  obtain ⟨rfl, q⟩ := LpSteps.acc_ok.mp k1
  obtain rfl := q.symm
  obtain ⟨_, y2, k2, p2⟩ := bind_ok.mp p1
  obtain ⟨_, y3, k3, p3⟩ := bind_ok.mp p2
  obtain ⟨-, q⟩ := LpSteps.acc_ok.mp k3
  obtain rfl := q.symm
  obtain ⟨_, y4, k4, p4⟩ := bind_ok.mp p3
  obtain ⟨_, y5, k5, p5⟩ := bind_ok.mp p4
  obtain ⟨_, y7, k7, p7⟩ := bind_ok.mp p5
  obtain ⟨-, q⟩ := load64_ok.mp k7
  obtain rfl := q.symm
  obtain ⟨_, y8, k8, p8⟩ := bind_ok.mp p7
  obtain ⟨_, y9, k9, p9⟩ := bind_ok.mp p8
  obtain ⟨-, q⟩ := load64_ok.mp k9
  obtain rfl := q.symm
  obtain ⟨_, y10, k10, p10⟩ := bind_ok.mp p9
  obtain ⟨_, y11, k11, p11⟩ := bind_ok.mp p10
  obtain ⟨rfl, q⟩ := load16_ok.mp k11
  obtain rfl := q.symm
  obtain ⟨_, y12, k12, -⟩ := bind_ok.mp p11
  clear q7 p0 p1 p2 p3 p4 p5 p7 p8 p9 p10 p11 k0 k1 k3 k7 k9 k11
  have w2 := store64_ok.mp k2; have w4 := store64_ok.mp k4; have w5 := store64_ok.mp k5;
  have w8 := store64_ok.mp k8; have w10 := store64_ok.mp k10
  have fit : new.toNat + 64 < 2 ^ 64 := by omega
  have put (o v : UInt64) (l : o.toNat + 8 ≤ 64) (y : SvmState) : Wrote new.toNat 64 y (y.writeU64 (new + o) v) := in64 l fit
  have wrote : Wrote new.toNat 64 s6 y10 := by
    rw [w10]
    refine Wrote.also ?_ (put _ _ (by decide) _)
    rw [w8]
    refine Wrote.also ?_ (put _ _ (by decide) _)
    rw [w5]
    refine Wrote.also ?_ (put _ _ (by decide) _)
    rw [w4]
    refine Wrote.also ?_ (put _ _ (by decide) _)
    rw [w2]
    exact put _ _ (by decide) _
  have at_ (o : UInt64) (l : o.toNat + 8 ≤ 64) : (new + o).toNat = new.toNat + o.toNat := plus (by omega)
  have a24 : (new + New.program).toNat = new.toNat + 24 := at_ New.program (by decide)
  have a64 : (new + New.offer).toNat = new.toNat + 64 := plus (show new.toNat + 64 < _ by omega)
  have a40 : (new + New.rentBase).toNat = new.toNat + 40 := at_ New.rentBase (by decide)
  have a48 : (new + New.rentPerByte).toNat = new.toNat + 48 := at_ New.rentPerByte (by decide)
  have prog5 : y5.readU64 (new + New.program) = program := by rw [w5]; exact SvmState.readU64_writeU64_same _ _ _
  have late (o : UInt64) (l : (new + o).toNat + 8 ≤ new.toNat + 40) : y10.readU64 (new + o) = y5.readU64 (new + o) := by
    rw [w10, (wrote64 _ (by omega)).r64 (.inl (by omega)) (by omega), w8, (wrote64 _ (by omega)).r64 (.inl (by omega)) (by omega)]
  have us := u6.wrote wrote (by omega)
  have ru := us.room; have lu := us.low
  have sp10 : y10.stackSp.toNat = s6.stackSp.toNat := by rw [wrote.sp]
  have same : readPubkey y10 (new + New.offer) = readPubkey s6 (new + New.offer) :=
    key_same (by omega) fun x x1 x2 => wrote.mem x (.inr (by omega))
  have one : (1 : UInt64).toNat < n := by change 1 < n; omega
  rw [inp.same u6.ran 1 one] at k12
  have near1 := (near (inp.acc 1 one) top).1
  generalize s.readU64 (arr + 8 * 1) = x at k12 near1 ⊢
  have dn := nd.1; have dm := nd.2; have gn := ng.1; have gm := ng.2
  have d33 : (data + 33).toNat = data.toNat + 33 := plus (by simp; omega)
  have a1 := near1.1; have a2 := near1.2
  have o8 : (x + 8).toNat = x.toNat + 8 := plus (by simp; omega)
  have o80 : (x + 80).toNat = x.toNat + 80 := plus (by simp; omega)
  obtain ⟨empty, b, v, ⟨bump, found⟩, w⟩ := indexed_place k12 (by omega) (by omega) (by omega)
    ((late _ (by omega)).trans prog5) (by omega) (by omega) ⟨by omega, a2⟩
  rw [half_copied v y10 b (data + 33) w, same, us.key (by omega) (by omega), us.key (by omega) (by omega),
    MarketUse.uses_bytes us (by omega) (by omega)] at found
  exact ⟨by rw [← us.r64 (by omega) (by omega)]; exact empty, _, offered, bump, found⟩

/-! ### The address of a record in use -/

/-- The block of `indexedDiff`: what is hashed, and the six slices that name it. -/
def words (y : SvmState) (a key program : UInt64) : SvmState :=
  (((((((((((y.writeU64 (a + 40) a).writeU64 (a + 48) 4).writeU64 (a + 56) key).writeU64 (a + 64) 32).writeU64 (a + 72) (a + 8)).writeU64
    (a + 80) 2).writeU64 (a + 88) (a + 4)).writeU64 (a + 96) 1).writeU64 (a + 104) program).writeU64 (a + 112) 32).writeU64
    (a + 120) (a + 16)).writeU64 (a + 128) 21

def text (w : SvmState) (a : UInt64) (tag : UInt32) (bump : UInt8) (index : UInt16) : SvmState :=
  ((((((w.writeU32 a tag).writeU8 (a + 4) bump).writeU64 (a + 16) 0x446d6172676f7250).writeU64 (a + 24) 0x6441646576697265).writeU32
    (a + 32) 0x73657264).writeU8 (a + 36) 0x73).writeU16 (a + 8) index

theorem words_wrote (y : SvmState) (a key program : UInt64) (fit : a.toNat + 168 < 2 ^ 64) :
    Wrote (a.toNat + 40) 96 y (words y a key program) := by
  have put {o v : UInt64} {z : SvmState} (l : 40 ≤ o.toNat) (l' : o.toNat + 8 ≤ 136) :
      Wrote (a.toNat + 40) 96 z (z.writeU64 (a + o) v) := by
    have e : (a + o).toNat = a.toNat + o.toNat := plus (by omega)
    exact (wrote64 z (p := a + o) (v := v) (by omega)).wide (by omega) (by omega)
  exact ((((((((((((put (by decide) (by decide)).also (put (by decide) (by decide))).also (put (by decide) (by decide))).also
    (put (by decide) (by decide))).also (put (by decide) (by decide))).also (put (by decide) (by decide))).also
    (put (by decide) (by decide))).also (put (by decide) (by decide))).also (put (by decide) (by decide))).also
    (put (by decide) (by decide))).also (put (by decide) (by decide))).also (put (by decide) (by decide)))

theorem text_wrote (w : SvmState) (a : UInt64) (tag : UInt32) (bump : UInt8) (index : UInt16) (fit : a.toNat + 168 < 2 ^ 64) :
    Wrote a.toNat 40 w (text w a tag bump index) := by
  have half {y : SvmState} : Wrote a.toNat 40 y (y.writeU16 (a + 8) index) := by
    have e : (a + 8).toNat = a.toNat + 8 := plus (by simp; omega)
    exact (CurveHandlers.wrote16 y (p := a + 8) (by omega)).wide (by omega) (by omega)
  have small : a.toNat + 40 < 2 ^ 64 := by omega
  exact (((((((wrote32 w (p := a) (v := tag) (by omega)).wide (by omega) (by omega)).also (in8 (o := 4) (by decide) small)).also
    (in64 (o := 16) (by decide) small)).also (in64 (o := 24) (by decide) small)).also (in32 (o := 32) (by decide) small)).also
    (in8 (o := 36) (by decide) small)).also half

/-- The four pieces of the text. -/
theorem text_reads (w : SvmState) (a : UInt64) (tag : UInt32) (bump : UInt8) (index : UInt16) (fit : a.toNat + 168 < 2 ^ 64) :
    let z := text w a tag bump index
    z.readBytes a 4 = u32ToLeBytes tag ∧ z.readBytes (a + 4) 1 = [bump] ∧
      z.readBytes (a + 8) 2 = (w.writeU16 (a + 8) index).readBytes (a + 8) 2 ∧ z.readBytes (a + 16) 21 = pdaMarkerBytes := by
  have at_ (o : UInt64) (l : o.toNat ≤ 168) : (a + o).toNat = a.toNat + o.toNat := plus (by omega)
  have o4 : (a + 4).toNat = a.toNat + 4 := at_ 4 (by decide)
  have o8 : (a + 8).toNat = a.toNat + 8 := at_ 8 (by decide)
  have o16 : (a + 16).toNat = a.toNat + 16 := at_ 16 (by decide)
  have o24 : (a + 24).toNat = a.toNat + 24 := at_ 24 (by decide)
  have o32 : (a + 32).toNat = a.toNat + 32 := at_ 32 (by decide)
  have o36 : (a + 36).toNat = a.toNat + 36 := at_ 36 (by decide)
  have mid (y : SvmState) : Wrote (a.toNat + 16) 24 y ((((y.writeU64 (a + 16) 0x446d6172676f7250).writeU64 (a + 24)
      0x6441646576697265).writeU32 (a + 32) 0x73657264).writeU8 (a + 36) 0x73) :=
    ((((wrote64 _ (by omega)).wide (by omega) (by omega)).also ((wrote64 _ (by omega)).wide (by omega) (by omega))).also
      ((wrote32 _ (by omega)).wide (by omega) (by omega))).also ((wrote8 _).wide (by omega) (by omega))
  have half (y : SvmState) : Wrote (a.toNat + 8) 2 y (y.writeU16 (a + 8) index) := by
    rw [← o8]; exact CurveHandlers.wrote16 y (by omega)
  intro z
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [z, text]
    rw [far_bytes (half _) (by omega) (by omega), far_bytes (mid _) (by omega) (by omega),
      far_bytes (wrote8 (w.writeU32 a tag) (p := a + 4) (v := bump)) (by omega) (by omega), SvmState.readBytes_eq_memReadBytes,
      memReadBytes_4_eq_u32ToLeBytes]
    exact congrArg u32ToLeBytes (readU32_writeU32_same w a tag)
  · dsimp only [z, text]
    rw [far_bytes (half _) (by omega) (by omega), far_bytes (mid _) (by omega) (by omega)]
    simp [SvmState.readBytes, SvmState.readU8, SvmState.writeU8]
  · simp [z, text, SvmState.readBytes, SvmState.writeU16, SvmState.writeU8, SvmState.readU8]
  · dsimp only [z, text]
    rw [far_bytes (half _) (by omega) (by omega)]
    have m := MarketUse.marker_bytes ((w.writeU32 a tag).writeU8 (a + 4) bump) (a + 8)
    simpa only [UInt64.add_assoc, UInt64.reduceAdd] using m

theorem digest_text (w : SvmState) (a key program : UInt64) (tag : UInt32) (bump : UInt8) (index : UInt16) (fit : a.toNat + 184 < 2 ^ 64)
    (nk : a.toNat + 168 ≤ key.toNat ∧ key.toNat + 32 ≤ 2 ^ 64) (ng : a.toNat + 168 ≤ program.toNat ∧ program.toNat + 32 ≤ 2 ^ 64) :
    (words (text w a tag bump index) a key program).readSliceVec (a + 40) 6 =
      seeds tag (readPubkey w key) ((w.writeU16 (a + 8) index).readBytes (a + 8) 2) ++ [bump] ++
        pubkeyToBytes (readPubkey w program) ++ pdaMarkerBytes := by
  have at_ (o : UInt64) (l : o.toNat ≤ 168) : (a + o).toNat = a.toNat + o.toNat := plus (by omega)
  have o4 : (a + 4).toNat = a.toNat + 4 := at_ 4 (by decide)
  have o8 : (a + 8).toNat = a.toNat + 8 := at_ 8 (by decide)
  have o16 : (a + 16).toNat = a.toNat + 16 := at_ 16 (by decide)
  have upper := words_wrote (text w a tag bump index) a key program (by omega)
  have lower := text_wrote w a tag bump index (by omega)
  have slices : let z := words (text w a tag bump index) a key program
      z.readU64 (a + 40) = a ∧ z.readU64 (a + 48) = 4 ∧ z.readU64 (a + 56) = key ∧ z.readU64 (a + 64) = 32 ∧
      z.readU64 (a + 72) = a + 8 ∧ z.readU64 (a + 80) = 2 ∧ z.readU64 (a + 88) = a + 4 ∧ z.readU64 (a + 96) = 1 ∧
      z.readU64 (a + 104) = program ∧ z.readU64 (a + 112) = 32 ∧ z.readU64 (a + 120) = a + 16 ∧ z.readU64 (a + 128) = 21 := by
    intro z
    dsimp only [z, words]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := first | decide | exact fit) only [past64, SvmState.readU64_writeU64_same]
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ := slices
  obtain ⟨r0, r1, r2, r3⟩ := text_reads w a tag bump index (by omega)
  have far {x : UInt64} (n : a.toNat + 168 ≤ x.toNat ∧ x.toNat + 32 ≤ 2 ^ 64) :
      (words (text w a tag bump index) a key program).readBytes x 32 = w.readBytes x 32 :=
    (far_bytes upper n.2 (.inr (by omega))).trans (far_bytes lower n.2 (.inr (by omega)))
  simp only [SvmState.readSliceVec, UInt64.add_assoc, UInt64.reduceAdd, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11,
    UInt64.reduceToNat]
  rw [far nk, far ng, far_bytes upper (by omega) (by omega), far_bytes upper (by omega) (by omega),
    far_bytes upper (by omega) (by omega), far_bytes upper (by omega) (by omega), r0, r1, r2, r3, key_bytes, key_bytes]
  simp only [seeds, List.append_assoc, List.append_nil]

theorem unpack_tag (tag : UInt32) (bump : UInt8) : (packTag tag bump).toUInt32 = tag := by
  unfold packTag
  apply UInt32.toBitVec_inj.mp
  ext i h
  simp

theorem unpack_bump (tag : UInt32) (bump : UInt8) : (packTag tag bump >>> 32).toUInt8 = bump := by
  unfold packTag
  apply UInt8.toBitVec_inj.mp
  ext i h
  simp [show 32 + i < 64 by omega, show ¬ 32 + i < 32 by omega, show i < 64 by omega, BitVec.getLsbD_eq_getElem h]

/-- **An address that `indexedDiff` finds equal** is the digest of the tag, the key, the index and the bump under the program. -/
theorem indexed_at {key program target : UInt64} {tag : UInt32} {bump : UInt8} {s u t : SvmState} {q : UInt64}
    (h : indexedDiff (packTag tag bump) key (u.readU16 q) program target s = .ok 0 t) (room : 200 ≤ s.stackSp.toNat)
    (nk : s.stackSp.toNat ≤ key.toNat ∧ key.toNat + 32 ≤ 2 ^ 64) (ng : s.stackSp.toNat ≤ program.toNat ∧ program.toNat + 32 ≤ 2 ^ 64)
    (nt : s.stackSp.toNat ≤ target.toNat ∧ target.toNat + 32 ≤ 2 ^ 64) :
    MarketUse.At (readPubkey s program) (seeds tag (readPubkey s key) (u.readBytes q 2)) (readPubkey s target) := by
  have := key.toNat_lt
  unfold indexedDiff at h
  rw [unpack_tag, unpack_bump] at h
  obtain ⟨a, w, al, h1⟩ := bind_ok.mp h
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (Nat.le_trans (by decide) room)
  rw [show (168 : UInt64).toNat = 168 from rfl] at e us
  steps [addressTail, Curve.part, GraduationMoney.store16_ok] at h1
  obtain ⟨r, w2, sha, r0, cmp⟩ := h1
  simp only [UInt64.reduceMul, UInt64.add_assoc, UInt64.reduceAdd] at sha
  have msg := digest_text w a key program tag bump (u.readU16 q) (by omega) (by omega) (by omega)
  have out := (text_wrote w a tag bump (u.readU16 q) (by omega)).wide (a := a.toNat) (n := 136) (by omega) (by omega) |>.also
    ((words_wrote (text w a tag bump (u.readU16 q)) a key program (by omega)).wide (by omega) (by omega))
  change sysSha256 (a + 40) 6 (a + 136) (words (text w a tag bump (u.readU16 q)) a key program) = _ at sha
  generalize words (text w a tag bump (u.readU16 q)) a key program = z at sha msg out
  have e8 : (a + 8).toNat = a.toNat + 8 := plus (by simp; omega)
  have e40 : (a + 40).toNat = a.toNat + 40 := plus (by simp; omega)
  have e136 : (a + 136).toNat = a.toNat + 136 := plus (by simp; omega)
  have spec := sysSha256_spec (a + 40) 6 (a + 136) z
  have ne (x : UInt64) (l : 0 < x.toNat) : x ≠ 0 := fun q => by rw [q] at l; exact absurd l (by decide)
  have aligned : (a + 40).toNat % 8 = 0 := Classical.byContradiction fun bad => by
    rw [spec.1 (.inr (.inl ⟨by decide, .inr bad⟩))] at sha
    cases sha
  have full : z.hasNullSlice (a + 40) (6 : UInt64).toNat = false := by
    cases q : z.hasNullSlice (a + 40) (6 : UInt64).toNat with
    | false => rfl
    | true => rw [spec.1 (.inr (.inr (.inr q)))] at sha; cases sha
  obtain ⟨s', ok, digest, frame⟩ := spec.2 (ne _ (by omega)) (.inr ⟨ne _ (by omega), aligned⟩) (by decide) full (by omega)
  rw [ok] at sha
  obtain ⟨rfl, rfl⟩ : (0 : UInt64) = r ∧ s' = w2 := by simpa using sha
  rw [show (6 : UInt64).toNat = 6 from rfl, msg, half_copied w u _ q (by omega), us.key ng.1 ng.2, us.key nk.1 nk.2] at digest
  have same : readPubkey s' (a + 136) = readPubkey s' target := by
    split at cmp
    · rename_i q; exact of_decide_eq_true q
    · exact absurd (pure_ok.mp cmp).1 (by decide)
  have still : readPubkey s' target = readPubkey s target := key_same nt.2 fun x x1 x2 =>
    (frame x (.inr (by omega))).trans ((out.mem x (.inr (by omega))).trans (us.mem x (by omega)))
  exact ⟨bump, by rw [← still, ← same, ← key_bytes, digest]⟩

/-- The offer of a curve record. -/
def offerAt (s : SvmState) (curve : UInt64) : Pubkey := readPubkey s (curve + 88 + Crv.offer)

/-- **What every instruction that uses a curve record has checked of it**: the account is the program's, has the length and the
    mark of a record, and stands at an address of the offer and the epoch that the record names. -/
theorem record_at {a program c : UInt64} {s t : SvmState} (h : curveRecord a program s = .ok c t) (room : 200 ≤ s.stackSp.toNat)
    (na : Near s a) (ng : Near s program) :
    readPubkey s (a + 40) = readPubkey s program ∧ s.readU64 (a + 80) = curveSize ∧ s.readU64 (a + 88) = curveMagic ∧
      MarketUse.At (readPubkey s program) (seeds curveTag (offerAt s a) (MarketUse.epochOf s a)) (readPubkey s (a + 8)) := by
  have a1 := na.1; have a2 := na.2; have g1 := ng.1; have g2 := ng.2
  unfold curveRecord at h
  obtain ⟨d, _, r, h1⟩ := bind_ok.mp h
  obtain ⟨rfl, q⟩ := CurveHandlers.record_ok r
  rw [q] at h1 r
  steps [Curve.record] at r
  have r0 := r
  clear r
  obtain ⟨_, _, k1, p1⟩ := bind_ok.mp h1
  obtain ⟨rfl, q1⟩ := load8_ok.mp k1
  rw [q1] at p1
  obtain ⟨_, _, k2, p2⟩ := bind_ok.mp p1
  obtain ⟨rfl, q2⟩ := load16_ok.mp k2
  rw [q2] at p2
  obtain ⟨z, w, k3, p3⟩ := bind_ok.mp p2
  obtain ⟨_, _, k4, -⟩ := bind_ok.mp p3
  obtain ⟨zero, -⟩ := require_ok.mp k4
  rw [eq_of_beq zero] at k3
  have em : (a + 88 + Crv.offer).toNat = a.toNat + 88 + Crv.offer.toNat := by
    rw [plus (by rw [plus (by simp; omega)]; simp [Crv.offer]; omega), plus (by simp; omega)]; rfl
  have e8 : (a + 8).toNat = a.toNat + 8 := plus (by simp; omega)
  have m : Crv.offer.toNat = 576 := by decide
  have r := indexed_at k3 room ⟨by omega, by omega⟩ (by omega) (by change _ ≤ (a + 8).toNat ∧ (a + 8).toNat + 32 ≤ _; omega)
  exact ⟨of_decide_eq_true r0.1, eq_of_beq r0.2.1, eq_of_beq r0.2.2.1, r⟩

/-! ### One record for an offer and an epoch -/

theorem Place.at {program offer key : Pubkey} {epoch : List UInt8} (p : Place program offer epoch key) :
    MarketUse.At program (seeds curveTag offer epoch) key := by
  obtain ⟨bump, p⟩ := p
  obtain ⟨-, -, digest, -⟩ := tryFindPda_some_spec _ _ p
  exact ⟨bump, digest⟩

/-- **The record in use is the one of its offer and epoch.** An accepted `openCurve` made the account `key` for an offer and an epoch, and
    an accepted `curveRecord` later found an offer and an epoch in the record there. If the two lists of seeds have no common address
    unless they are the same (`Apart`), then the record names the offer and epoch that it was opened for, and the
    account stands at their canonical address. -/
theorem in_place {program offer offer' key : Pubkey} {epoch epoch' : List UInt8} (opened : Place program offer' epoch' key)
    (used : MarketUse.At program (seeds curveTag offer epoch) key)
    (apart : MarketUse.Apart program (seeds curveTag offer epoch) (seeds curveTag offer' epoch')) :
    offer = offer' ∧ epoch = epoch' ∧ Place program offer epoch key := by
  obtain ⟨rfl, rfl⟩ := MarketUse.seeds_same (apart key used opened.at)
  exact ⟨rfl, rfl, opened⟩

/-- **An offer and an epoch have one curve record**, stated for two accepted runs of `openCurve`: if both name the same program, the
    same coin, the same six terms and the same epoch, both were given the same account. The second one found no data there either. Whether the
    record stays in between is not said. -/
theorem opens_once {arr data program arr' data' program' : UInt64} {n n' : Nat} {u u' : Unit} {s t s' t' : SvmState}
    (first : openCurve arr data program s = .ok u t) (i : Input s arr n) (big : 11 < n) (room : 1000 ≤ s.stackSp.toNat)
    (nd : Near s data) (ng : Near s program) (second : openCurve arr' data' program' s' = .ok u' t') (i' : Input s' arr' n')
    (big' : 11 < n') (room' : 1000 ≤ s'.stackSp.toNat) (nd' : Near s' data') (ng' : Near s' program')
    (one : readPubkey s' program' = readPubkey s program) (coin : readPubkey s' (data' + 1) = readPubkey s (data + 1))
    (target : s'.readU64 (data' + 59) = s.readU64 (data + 59)) (fee : s'.readU16 (data' + 67) = s.readU16 (data + 67))
    (trading : s'.readU16 (data' + 69) = s.readU16 (data + 69))
    (leverage : s'.readU8 (data' + 71) = s.readU8 (data + 71)) (price : readPubkey s' (data' + 72) = readPubkey s (data + 72))
    (kind : s'.readU8 (data' + 104) = s.readU8 (data + 104))
    (epoch : s'.readBytes (data' + 33) 2 = s.readBytes (data + 33) 2) :
    readPubkey s' (s'.readU64 (arr' + 8 * 1) + 8) = readPubkey s (s.readU64 (arr + 8 * 1) + 8) ∧
      s'.readU64 (s'.readU64 (arr' + 8 * 1) + 80) = 0 := by
  obtain ⟨-, o, made, p⟩ := open_place first i big room nd ng
  obtain ⟨empty, o', made', p'⟩ := open_place second i' big' room' nd' ng'
  rw [coin, target, fee, trading, leverage, price, kind] at made'
  rw [one, epoch, made'.one made] at p'
  exact ⟨p'.one p, empty⟩

/-! ### Another kind, another address -/

/-- Offers of different kinds have different texts, whatever the other terms are: the kind is the last byte. -/
theorem kind_text {coin coin' price price' : Pubkey} {target target' : UInt64} {fee fee' trading trading' : UInt16}
    {leverage leverage' kind kind' : UInt8} (other : kind ≠ kind') :
    offerText coin target fee trading leverage price kind ≠ offerText coin' target' fee' trading' leverage' price' kind' := fun q => by
  have last {c : Pubkey} {t : UInt64} {f g : UInt16} {l k : UInt8} {p : Pubkey} : (offerText c t f g l p k).getLast? = some k := by
    have e : offerText c t f g l p k =
        (u64ToLeBytes offerDomain ++ (pubkeyToBytes c ++ (u64ToLeBytes t ++ (half f ++ (half g ++ (l :: pubkeyToBytes p)))))) ++ [k] := by
      simp only [offerText, List.append_assoc, List.cons_append]
    rw [e, List.getLast?_concat]
  have e := congrArg List.getLast? q
  rw [last, last] at e
  exact other (Option.some.inj e)

/-- The offer's text that the data at `data` name, for the coin and the terms of an opening. -/
def textAt (s : SvmState) (data : UInt64) : List UInt8 :=
  offerText (readPubkey s (data + 1)) (s.readU64 (data + 59)) (s.readU16 (data + 67)) (s.readU16 (data + 69)) (s.readU8 (data + 71))
    (readPubkey s (data + 72)) (s.readU8 (data + 104))

/-- **A curve of another kind stands at another address.** Two accepted runs of `openCurve` of one program whose data name
    different kinds were given different accounts, whatever else their data say. Two things are assumed of SHA-256, each for the
    two openings in question only: their two texts do not share a digest (`digest`), and the seeds of their two digests no
    address (`apart`). -/
theorem kind_apart {arr data program arr' data' program' : UInt64} {n n' : Nat} {u u' : Unit} {s t s' t' : SvmState}
    (first : openCurve arr data program s = .ok u t) (i : Input s arr n) (big : 11 < n) (room : 1000 ≤ s.stackSp.toNat)
    (nd : Near s data) (ng : Near s program) (second : openCurve arr' data' program' s' = .ok u' t') (i' : Input s' arr' n')
    (big' : 11 < n') (room' : 1000 ≤ s'.stackSp.toNat) (nd' : Near s' data') (ng' : Near s' program')
    (one : readPubkey s' program' = readPubkey s program) (other : s'.readU8 (data' + 104) ≠ s.readU8 (data + 104))
    (digest : Sha256.hash (textAt s' data') = Sha256.hash (textAt s data) → textAt s' data' = textAt s data)
    (apart : ∀ offer offer' : Pubkey, pubkeyToBytes offer = Sha256.hash (textAt s data) →
      pubkeyToBytes offer' = Sha256.hash (textAt s' data') →
      MarketUse.Apart (readPubkey s program) (seeds curveTag offer' (s'.readBytes (data' + 33) 2))
        (seeds curveTag offer (s.readBytes (data + 33) 2))) :
    readPubkey s' (s'.readU64 (arr' + 8 * 1) + 8) ≠ readPubkey s (s.readU64 (arr + 8 * 1) + 8) := fun q => by
  obtain ⟨-, o, made, p⟩ := open_place first i big room nd ng
  obtain ⟨-, o', made', p'⟩ := open_place second i' big' room' nd' ng'
  rw [one, q] at p'
  obtain ⟨e, -, -⟩ := in_place p p'.at (apart o o' made made')
  rw [e] at made'
  exact kind_text other (digest (made'.symm.trans made))

end PerpUpG0004.CurvePlace
