/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  A closed request or lot: what its address holds, and what the program writes, and leaves unwritten, when it creates a
  record there again.
-/
import PerpUpG0003.LpDrawn
import PerpUpG0003.LpRedeemLot

namespace PerpUpG0003.LpRecreate

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0003.LpHandlers
  PerpUpG0003.LpLots PerpUpG0003.LpRequests PerpUpG0003.Wrapper

/-- A word of zeros leaves a zero byte zero, wherever it is written. -/
theorem zero_stays (s : SvmState) {p x : UInt64} (w : p.toNat + 8 < 2 ^ 64) (h : s.mem x = 0) : (s.writeU64 p 0).mem x = 0 := by
  by_cases k : p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 8
  · exact mem_writeU64_zero_inside s p x w k.1 k.2
  · exact (mem_writeU64_outside_nat s p x 0 w (by omega)).trans h

/-- `clearKey` leaves its 32 bytes zero and no zero byte anywhere else other than zero. -/
theorem key_cleared {p : UInt64} {u : Unit} {s t : SvmState} (h : clearKey p s = .ok u t) (w : p.toNat + 32 < 2 ^ 64) (x : UInt64)
    (z : s.mem x = 0 ∨ p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 32) : t.mem x = 0 := by
  have at' (o : UInt64) (l : o.toNat ≤ 24) : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  have o8 : (p + 8).toNat = p.toNat + 8 := at' 8 (by decide)
  have o16 : (p + 16).toNat = p.toNat + 16 := at' 16 (by decide)
  have o24 : (p + 24).toNat = p.toNat + 24 := at' 24 (by decide)
  steps [clearKey] at h
  subst h
  rcases z with z | z
  · exact zero_stays _ (by omega) (zero_stays _ (by omega) (zero_stays _ (by omega) (zero_stays _ (by omega) z)))
  · by_cases a : x.toNat < p.toNat + 8
    · exact zero_stays _ (by omega) (zero_stays _ (by omega) (zero_stays _ (by omega)
        (mem_writeU64_zero_inside _ _ _ (by omega) z.1 a)))
    by_cases b : x.toNat < p.toNat + 16
    · exact zero_stays _ (by omega) (zero_stays _ (by omega) (mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)))
    by_cases c : x.toNat < p.toNat + 24
    · exact zero_stays _ (by omega) (mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega))
    exact mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)

/-- **`giveBack` leaves an account that the program's creation path accepts as free**: no data, and the owner all zero,
    which is the system program. Its data bytes stay as they are. -/
theorem given_back {a dest : UInt64} {u : Unit} {s t : SvmState} (h : giveBack a dest s = .ok u t) (w1 : Account a) (w2 : Account dest)
    (d : a = dest ∨ a.toNat + extent ≤ dest.toNat ∨ dest.toNat + extent ≤ a.toNat) :
    (t.readU64 (a + 80) = 0 ∧ readPubkey t (a + 40) = ⟨0, 0, 0, 0⟩) ∧
      ∀ x : UInt64, a.toNat + 88 ≤ x.toNat → x.toNat < a.toNat + 384 → t.mem x = s.mem x := by
  have gone := give_ok h w1 w2 d
  have l1 := w1.2; have l2 := w2.2
  have e4 : extent = 10328 := rfl
  have at' (o : UInt64) (l : o.toNat ≤ 512) : (a + o).toNat = a.toNat + o.toNat := plus (by omega)
  have o40 : (a + 40).toNat = a.toNat + 40 := at' 40 (by decide)
  have o72 : (a + ABI.accLamportsOffset).toNat = a.toNat + 72 := at' 72 (by decide)
  have o80 : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := at' 80 (by decide)
  have e72 : (dest + ABI.accLamportsOffset).toNat = dest.toNat + 72 := plus (n := 72) (by simp; omega)
  steps [giveBack, AccountView.lamports, AccountView.setLamports] at h
  obtain ⟨_, m, c, -, rfl⟩ := h
  have op : AccountView.ownerPtr a = a + 40 := rfl
  rw [op] at c
  have w80 := wrote64 s (p := a + ABI.accDataLenOffset) (v := 0) (by omega)
  have key : ∀ x : UInt64, a.toNat + 40 ≤ x.toNat → x.toNat < a.toNat + 72 → m.mem x = 0 :=
    fun x p q => key_cleared c (by omega) x (.inr (by omega))
  have rest := clear_ok c (by omega)
  have far : dest.toNat + 80 ≤ a.toNat + 40 ∨ a.toNat + 72 ≤ dest.toNat + 72 := by
    rcases d with rfl | d | d <;> omega
  have far2 : dest.toNat + 80 ≤ a.toNat + 88 ∨ a.toNat + 384 ≤ dest.toNat + 72 := by
    rcases d with rfl | d | d <;> omega
  refine ⟨⟨gone, ?_⟩, fun x p q => ?_⟩
  · have word (p : UInt64) (lo : a.toNat + 40 ≤ p.toNat) (hi : p.toNat + 8 ≤ a.toNat + 72) :
        ((m.writeU64 (a + ABI.accLamportsOffset) 0).writeU64 (dest + ABI.accLamportsOffset)
          (m.readU64 (dest + ABI.accLamportsOffset) + m.readU64 (a + ABI.accLamportsOffset))).readU64 p = 0 := by
      refine (read64_same (s := m.writeU64 p 0) (by omega) fun x q r => ?_).trans (SvmState.readU64_writeU64_same ..)
      have w7 := wrote64 m (p := a + ABI.accLamportsOffset) (v := 0) (by omega)
      have w8 := wrote64 (m.writeU64 (a + ABI.accLamportsOffset) 0) (p := dest + ABI.accLamportsOffset)
        (v := m.readU64 (dest + ABI.accLamportsOffset) + m.readU64 (a + ABI.accLamportsOffset)) (by omega)
      rw [mem_writeU64_zero_inside m p x (by omega) q r]
      refine (w8.mem x (by omega)).trans ((w7.mem x (by omega)).trans (key x (by omega) (by omega)))
    have c8 : (a + 40 + 8).toNat = a.toNat + 48 := by rw [plus (by simp; omega), o40]; rfl
    have c16 : (a + 40 + 16).toNat = a.toNat + 56 := by rw [plus (by simp; omega), o40]; rfl
    have c24 : (a + 40 + 24).toNat = a.toNat + 64 := by rw [plus (by simp; omega), o40]; rfl
    simp only [readPubkey, Pubkey.mk.injEq]
    exact ⟨word _ (by omega) (by omega), word _ (by omega) (by omega), word _ (by omega) (by omega), word _ (by omega) (by omega)⟩
  · have w7 := wrote64 m (p := a + ABI.accLamportsOffset) (v := 0) (by omega)
    have w8 := wrote64 (m.writeU64 (a + ABI.accLamportsOffset) 0) (p := dest + ABI.accLamportsOffset)
      (v := m.readU64 (dest + ABI.accLamportsOffset) + m.readU64 (a + ABI.accLamportsOffset)) (by omega)
    exact (w8.mem x (by omega)).trans ((w7.mem x (by omega)).trans ((rest.mem x (by omega)).trans (w80.mem x (by omega))))

/-- A word whose eight bytes are zero is zero. -/
theorem zero_word {s : SvmState} {p : UInt64} (w : p.toNat + 8 < 2 ^ 64)
    (h : ∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + 8 → s.mem x = 0) : s.readU64 p = 0 :=
  (read64_same (s := s.writeU64 p 0) (by omega) fun x a b => (h x a b).trans (mem_writeU64_zero_inside s p x w a b).symm).trans
    (SvmState.readU64_writeU64_same ..)

/-- **A closed lot is empty and free.** After `closeLot` all 104 bytes of the lot's data are zero, the account has no data
    and belongs to the system program: the program's creation path would accept its address again. -/
theorem lot_wiped {a dest : UInt64} {u : Unit} {s t : SvmState} (h : closeLot a dest s = .ok u t) (w1 : Account a) (w2 : Account dest)
    (d : a = dest ∨ a.toNat + extent ≤ dest.toNat ∨ dest.toNat + extent ≤ a.toNat) :
    (t.readU64 (a + 80) = 0 ∧ readPubkey t (a + 40) = ⟨0, 0, 0, 0⟩) ∧
      ∀ x : UInt64, a.toNat + 88 ≤ x.toNat → x.toNat < a.toNat + 88 + 104 → t.mem x = 0 := by
  have l1 := w1.2
  have r88 : (a + 88).toNat = a.toNat + 88 := plus (by simp; omega)
  steps [closeLot] at h
  have data : AccountView.dataPtr a = a + 88 := rfl
  rw [data] at h
  obtain ⟨_, s1, c1, _, s2, c2, _, s3, c3, g⟩ := h
  generalize a + 88 = b at c1 c2 c3 g r88
  have at' (o : UInt64) (l : o.toNat ≤ 96) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  have o32 : (b + 32).toNat = b.toNat + 32 := at' 32 (by decide)
  have o64 : (b + 64).toNat = b.toNat + 64 := at' 64 (by decide)
  have o96 : (b + 96).toNat = b.toNat + 96 := at' 96 (by decide)
  obtain ⟨free, same⟩ := given_back g w1 w2 d
  refine ⟨free, fun x p q => (same x p (by omega)).trans ?_⟩
  by_cases k1 : x.toNat < b.toNat + 32
  · exact zero_stays _ (by omega) (key_cleared c3 (by omega) x (.inl (key_cleared c2 (by omega) x (.inl (key_cleared c1 (by omega) x (.inr (by omega)))))))
  by_cases k2 : x.toNat < b.toNat + 64
  · exact zero_stays _ (by omega) (key_cleared c3 (by omega) x (.inl (key_cleared c2 (by omega) x (.inr (by omega)))))
  by_cases k3 : x.toNat < b.toNat + 96
  · exact zero_stays _ (by omega) (key_cleared c3 (by omega) x (.inr (by omega)))
  exact mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)

/-- **A closed request is empty and free.** After `closeRequest` all 208 bytes of its data are zero, the account has no
    data and belongs to the system program. -/
theorem request_wiped {a dest : UInt64} {u : Unit} {s t : SvmState} (h : closeRequest a dest s = .ok u t) (w1 : Account a)
    (w2 : Account dest) (d : a = dest ∨ a.toNat + extent ≤ dest.toNat ∨ dest.toNat + extent ≤ a.toNat) :
    (t.readU64 (a + 80) = 0 ∧ readPubkey t (a + 40) = ⟨0, 0, 0, 0⟩) ∧
      ∀ x : UInt64, a.toNat + 88 ≤ x.toNat → x.toNat < a.toNat + 88 + 208 → t.mem x = 0 := by
  have l1 := w1.2
  have r88 : (a + 88).toNat = a.toNat + 88 := plus (by simp; omega)
  steps [closeRequest] at h
  have data : AccountView.dataPtr a = a + 88 := rfl
  rw [data] at h
  obtain ⟨_, s1, c1, _, s2, c2, _, s3, c3, _, s4, c4, _, s5, c5, _, s6, c6, g⟩ := h
  generalize a + 88 = b at c1 c2 c3 c4 c5 c6 g r88
  have at' (o : UInt64) (l : o.toNat ≤ 200) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  have o32 : (b + 32).toNat = b.toNat + 32 := at' 32 (by decide)
  have o64 : (b + 64).toNat = b.toNat + 64 := at' 64 (by decide)
  have o96 : (b + 96).toNat = b.toNat + 96 := at' 96 (by decide)
  have o128 : (b + 128).toNat = b.toNat + 128 := at' 128 (by decide)
  have o160 : (b + 160).toNat = b.toNat + 160 := at' 160 (by decide)
  have o192 : (b + 192).toNat = b.toNat + 192 := at' 192 (by decide)
  have o200 : (b + 200).toNat = b.toNat + 200 := at' 200 (by decide)
  obtain ⟨free, same⟩ := given_back g w1 w2 d
  refine ⟨free, fun x p q => (same x p (by omega)).trans ?_⟩
  by_cases k8 : b.toNat + 200 ≤ x.toNat
  · exact mem_writeU64_zero_inside _ (b + 200) x (by omega) (by omega) (by omega)
  refine zero_stays _ (by omega) ?_
  by_cases k7 : b.toNat + 192 ≤ x.toNat
  · exact mem_writeU64_zero_inside _ (b + 192) x (by omega) (by omega) (by omega)
  refine zero_stays _ (by omega) ?_
  have keep1 : x.toNat < b.toNat + 32 → s1.mem x = 0 := fun _ => key_cleared c1 (by omega) x (.inr (by omega))
  have keep2 : x.toNat < b.toNat + 64 → s2.mem x = 0 := fun k => key_cleared c2 (by omega) x (by
    by_cases h : x.toNat < b.toNat + 32
    · exact .inl (keep1 h)
    · exact .inr (by omega))
  have keep3 : x.toNat < b.toNat + 96 → s3.mem x = 0 := fun k => key_cleared c3 (by omega) x (by
    by_cases h : x.toNat < b.toNat + 64
    · exact .inl (keep2 h)
    · exact .inr (by omega))
  have keep4 : x.toNat < b.toNat + 128 → s4.mem x = 0 := fun k => key_cleared c4 (by omega) x (by
    by_cases h : x.toNat < b.toNat + 96
    · exact .inl (keep3 h)
    · exact .inr (by omega))
  have keep5 : x.toNat < b.toNat + 160 → s5.mem x = 0 := fun k => key_cleared c5 (by omega) x (by
    by_cases h : x.toNat < b.toNat + 128
    · exact .inl (keep4 h)
    · exact .inr (by omega))
  refine key_cleared c6 (by omega) x ?_
  by_cases h : x.toNat < b.toNat + 160
  · exact .inl (keep5 h)
  · exact .inr (by omega)

/-- `writeHead` writes bytes 0 to 10 and 12 to 15 of the request's data, not the state byte at 11. -/
theorem head_skips {ask r : UInt64} {u : Unit} {t v : SvmState} (h : writeHead ask r t = .ok u v) (x : UInt64)
    (w : r.toNat + 208 < 2 ^ 64) (out : x.toNat = r.toNat + 11 ∨ r.toNat + 16 ≤ x.toNat) : v.mem x = t.mem x := by
  have rb (o : UInt64) (l : o.toNat ≤ 12) : (r + o).toNat = r.toNat + o.toNat := plus (by omega)
  have b0 : (r + 0).toNat = r.toNat := rb 0 (by decide)
  have b8 : (r + Req.bump).toNat = r.toNat + 8 := rb _ (by decide)
  have b9 : (r + Req.kind).toNat = r.toNat + 9 := rb _ (by decide)
  have b10 : (r + Req.flags).toNat = r.toNat + 10 := rb _ (by decide)
  have b12 : (r + Req.nonce).toNat = r.toNat + 12 := rb _ (by decide)
  unfold writeHead at h
  obtain ⟨_, s1, e1, h1⟩ := bind_ok.mp h
  have f1 : s1.mem x = t.mem x := by rw [store64_ok.mp e1]; exact (wrote64 _ (by omega)).mem x (by omega)
  obtain ⟨_, s1', e2, h2⟩ := bind_ok.mp h1
  obtain ⟨-, rfl⟩ := load64_ok.mp e2
  obtain ⟨_, s2, e3, h3⟩ := bind_ok.mp h2
  have f2 : s2.mem x = t.mem x := by rw [store8_ok.mp e3]; exact ((wrote8 _).mem x (by omega)).trans f1
  obtain ⟨_, s2', e4, h4⟩ := bind_ok.mp h3
  obtain ⟨-, rfl⟩ := load64_ok.mp e4
  obtain ⟨_, s3, e5, h5⟩ := bind_ok.mp h4
  have f3 : s3.mem x = t.mem x := by rw [store8_ok.mp e5]; exact ((wrote8 _).mem x (by omega)).trans f2
  obtain ⟨_, s3', e6, h6⟩ := bind_ok.mp h5
  obtain ⟨-, rfl⟩ := load64_ok.mp e6
  obtain ⟨_, s4, e7, h7⟩ := bind_ok.mp h6
  have f4 : s4.mem x = t.mem x := by rw [store8_ok.mp e7]; exact ((wrote8 _).mem x (by omega)).trans f3
  obtain ⟨_, s4', e8, h8⟩ := bind_ok.mp h7
  obtain ⟨-, rfl⟩ := load32_ok.mp e8
  rw [store32_ok.mp h8]
  exact ((wrote32 _ (by omega)).mem x (by omega)).trans f4

/-- `writeTail` does not write the two owed amounts, bytes 184 to 199. -/
theorem tail_skips {ask r : UInt64} {u : Unit} {t v : SvmState} (h : writeTail ask r t = .ok u v) (x : UInt64)
    (w : r.toNat + 208 < 2 ^ 64) (out : x.toNat < r.toNat + 144 ∨ r.toNat + 180 ≤ x.toNat ∧ x.toNat < r.toNat + 200) :
    v.mem x = t.mem x := by
  have rb (o : UInt64) (l : o.toNat ≤ 200) : (r + o).toNat = r.toNat + o.toNat := plus (by omega)
  have b144 : (r + Req.amount).toNat = r.toNat + 144 := rb _ (by decide)
  have b152 : (r + Req.minOut).toNat = r.toNat + 152 := rb _ (by decide)
  have b160 : (r + Req.requestSlot).toNat = r.toNat + 160 := rb _ (by decide)
  have b168 : (r + Req.requestTime).toNat = r.toNat + 168 := rb _ (by decide)
  have b176 : (r + Req.lockLot).toNat = r.toNat + 176 := rb _ (by decide)
  have b200 : (r + Req.maxForfeit).toNat = r.toNat + 200 := rb _ (by decide)
  unfold writeTail at h
  obtain ⟨_, s1', e1, h1⟩ := bind_ok.mp h
  obtain ⟨-, rfl⟩ := load64_ok.mp e1
  obtain ⟨_, s1, e2, h2⟩ := bind_ok.mp h1
  have f1 : s1.mem x = s1'.mem x := by rw [store64_ok.mp e2]; exact (wrote64 _ (by omega)).mem x (by omega)
  obtain ⟨_, s2', e3, h3⟩ := bind_ok.mp h2
  obtain ⟨-, rfl⟩ := load64_ok.mp e3
  obtain ⟨_, s2, e4, h4⟩ := bind_ok.mp h3
  have f2 : s2.mem x = s1'.mem x := by rw [store64_ok.mp e4]; exact ((wrote64 _ (by omega)).mem x (by omega)).trans f1
  obtain ⟨_, s3', e5, h5⟩ := bind_ok.mp h4
  obtain ⟨-, rfl⟩ := load64_ok.mp e5
  obtain ⟨_, s3, e6, h6⟩ := bind_ok.mp h5
  have f3 : s3.mem x = s1'.mem x := by rw [store64_ok.mp e6]; exact ((wrote64 _ (by omega)).mem x (by omega)).trans f2
  obtain ⟨_, s4', e7, h7⟩ := bind_ok.mp h6
  obtain ⟨-, rfl⟩ := load64_ok.mp e7
  obtain ⟨_, s4, e8, h8⟩ := bind_ok.mp h7
  have f4 : s4.mem x = s1'.mem x := by rw [store64_ok.mp e8]; exact ((wrote64 _ (by omega)).mem x (by omega)).trans f3
  obtain ⟨_, s5', e9, h9⟩ := bind_ok.mp h8
  obtain ⟨-, rfl⟩ := load32_ok.mp e9
  obtain ⟨_, s5, e10, h10⟩ := bind_ok.mp h9
  have f5 : s5.mem x = s1'.mem x := by rw [store32_ok.mp e10]; exact ((wrote32 _ (by omega)).mem x (by omega)).trans f4
  obtain ⟨_, s6', e11, h11⟩ := bind_ok.mp h10
  obtain ⟨-, rfl⟩ := load64_ok.mp e11
  rw [store64_ok.mp h11]
  exact ((wrote64 _ (by omega)).mem x (by omega)).trans f5

/-- The three parts of `writeRequest` together leave the state byte and bytes 184 to 199 alone. -/
theorem three_skips {ask r : UInt64} {u1 u3 : Unit} {t t1 t2 v : SvmState} (h1 : writeHead ask r t = .ok u1 t1)
    (w2 : Wrote (r.toNat + 16) 128 t1 t2) (h3 : writeTail ask r t2 = .ok u3 v) (x : UInt64) (w : r.toNat + 208 < 2 ^ 64)
    (out : x.toNat = r.toNat + 11 ∨ r.toNat + 184 ≤ x.toNat ∧ x.toNat < r.toNat + 200) : v.mem x = t.mem x :=
  (tail_skips h3 x w (by omega)).trans ((w2.mem x (by omega)).trans (head_skips h1 x w (by omega)))

/-- A word inside bytes 184 to 199 of a record whose bytes there are unchanged is unchanged. -/
theorem owed_kept {t v : SvmState} {r : UInt64} (w : r.toNat + 208 < 2 ^ 63)
    (all : ∀ x : UInt64, x.toNat = r.toNat + 11 ∨ r.toNat + 184 ≤ x.toNat ∧ x.toNat < r.toNat + 200 → v.mem x = t.mem x)
    (o : UInt64) (lo : 184 ≤ o.toNat) (hi : o.toNat + 8 ≤ 200) : v.readU64 (r + o) = t.readU64 (r + o) := by
  have e : (r + o).toNat = r.toNat + o.toNat := plus (by omega)
  exact read64_same (by omega) fun x p q => all x (.inr (by omega))

/-- **A new request owes nothing that was not there before.** `writeRequest` leaves the state byte and the two owed
    amounts as they are: a new request is pending and owes nothing exactly when its account was allocated with zeros
    there. -/
theorem new_request_blank {ask : UInt64} {u : Unit} {t v : SvmState} (h : writeRequest ask t = .ok u v)
    (w : ask.toNat + 152 ≤ ACC_MEM_LO.toNat)
    (a : Account (t.readU64 (ask + Ask.request))) (ap : Beside t (t.readU64 (ask + Ask.pool)) (t.readU64 (ask + Ask.request)))
    (au : Beside t (t.readU64 ask) (t.readU64 (ask + Ask.request)))
    (aq : Beside t (t.readU64 (ask + Ask.quoteAcc)) (t.readU64 (ask + Ask.request)))
    (ah : Beside t (t.readU64 (ask + Ask.shareAcc)) (t.readU64 (ask + Ask.request))) :
    let r := t.readU64 (ask + Ask.request) + 88
    v.readU8 (r + Req.state) = t.readU8 (r + Req.state) ∧ v.readU64 (r + Req.owedQuote) = t.readU64 (r + Req.owedQuote) ∧
      v.readU64 (r + Req.owedShares) = t.readU64 (r + Req.owedShares) := by
  intro r
  have dr : r = t.readU64 (ask + Ask.request) + 88 := rfl
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have a1 := a.1; have a2 := a.2
  have r88 : r.toNat = (t.readU64 (ask + Ask.request)).toNat + 88 := plus (by simp; omega)
  have split : writeRequest ask = loadU64 ask Ask.request >>= fun q =>
      writeHead ask (q + 88) >>= fun _ => writeKeys ask (q + 88) >>= fun _ => writeTail ask (q + 88) := by
    simp only [writeRequest, writeHead, writeKeys, writeTail, bind_next]
    rfl
  rw [split] at h
  obtain ⟨q, u0, e, h⟩ := bind_ok.mp h
  obtain ⟨rfl, k⟩ := load64_ok.mp e
  subst u0
  obtain ⟨_, t1, h1, h⟩ := bind_ok.mp h
  obtain ⟨_, t2, h2, h3⟩ := bind_ok.mp h
  rw [← dr] at h1 h2 h3
  clear_value r
  have low : ACC_MEM_LO.toNat ≤ r.toNat := by omega
  have high : r.toNat + 208 < 2 ^ 63 := by omega
  have rb (o : UInt64) (l : o.toNat ≤ 208) : (r + o).toNat = r.toNat + o.toNat := plus (by omega)
  have b8 : (r + Req.bump).toNat = r.toNat + 8 := rb _ (by decide)
  have b9 : (r + Req.kind).toNat = r.toNat + 9 := rb _ (by decide)
  have b10 : (r + Req.flags).toNat = r.toNat + 10 := rb _ (by decide)
  have b11 : (r + Req.state).toNat = r.toNat + 11 := rb _ (by decide)
  have b12 : (r + Req.nonce).toNat = r.toNat + 12 := rb _ (by decide)
  have b144 : (r + Req.amount).toNat = r.toNat + 144 := rb _ (by decide)
  have b152 : (r + Req.minOut).toNat = r.toNat + 152 := rb _ (by decide)
  have b160 : (r + Req.requestSlot).toNat = r.toNat + 160 := rb _ (by decide)
  have b168 : (r + Req.requestTime).toNat = r.toNat + 168 := rb _ (by decide)
  have b176 : (r + Req.lockLot).toNat = r.toNat + 176 := rb _ (by decide)
  have b184 : (r + Req.owedQuote).toNat = r.toNat + 184 := rb _ (by decide)
  have b192 : (r + Req.owedShares).toNat = r.toNat + 192 := rb _ (by decide)
  have b200 : (r + Req.maxForfeit).toNat = r.toNat + 200 := rb _ (by decide)
  have word (o : UInt64) (l : o.toNat ≤ 144) {s' : SvmState} {n : Nat} (f : Wrote r.toNat n t s') (hn : n ≤ 208) :
      s'.readU64 (ask + o) = t.readU64 (ask + o) := by
    have eo : (ask + o).toNat = ask.toNat + o.toNat := plus (by omega)
    exact f.r64 (by omega) (by omega)
  have w1' : Wrote r.toNat 16 t t1 := (head_written h1 w low high).2.wide (by omega) (by omega)
  have user1 : t1.readU64 ask = t.readU64 ask := by
    have z := word 0 (by decide) w1' (by omega)
    rwa [UInt64.add_zero] at z
  have same (o : UInt64) (l : o.toNat ≤ 144) := word o l w1' (by omega)
  have w2 := (keys_written h2 w low high (q := t.readU64 (ask + Ask.request))
    (by rw [same _ (by decide)]; exact ap) (by rw [user1]; exact au) (by rw [same _ (by decide)]; exact aq)
    (by rw [same _ (by decide)]; exact ah) dr.symm).2
  have all := fun x => three_skips h1 w2 h3 x (Nat.lt_trans high (by decide))
  exact ⟨all _ (.inl b11), owed_kept high all Req.owedQuote (by decide) (by decide),
    owed_kept high all Req.owedShares (by decide) (by decide)⟩

/-- **A request that is not finished cannot be collected.** `collectRequest` needs the state byte to be "collectible"; a
    new request whose account was allocated with zeros is pending. -/
theorem pending_uncollectable {arr program : UInt64} {s : SvmState} (i : Input s arr 10) (own : Near s program)
    (room : 2048 ≤ s.stackSp.toNat) (pending : (s.readU8 (s.readU64 (arr + 8 * 2) + 88 + Req.state)).toUInt64 ≠ stateCollectible) :
    ∀ u t, collectRequest arr program s ≠ .ok u t :=
  fun u t h => pending ((collect_request i own room).2 u t h).bound.2.2

/-- **A new reservation locks nothing that was not there before.** The writes of `reserveLot` after the allocation leave
    the lot's share count as it is, and set the epoch to the one they are given, which `reserveLot` reads from the pool's
    lock epoch. -/
theorem new_lot_blank {ask lot user epoch p : UInt64} {bump : UInt8} {u : Unit} {t v : SvmState}
    (h : LpRequests.lotTail ask (lot + 88) user (p + 8) epoch bump t = .ok u v) (w : ask.toNat + 152 ≤ ACC_MEM_LO.toNat)
    (a : Account lot) (ap : Beside t p lot) (au : Beside t user lot) :
    v.readU64 (lot + 88 + Lot.lock) = t.readU64 (lot + 88 + Lot.lock) ∧ v.readU64 (lot + 88 + Lot.epoch) = epoch := by
  obtain ⟨written_, frame⟩ := LpRequests.lot_written h w a ap au
  have a2 := a.2
  have r88 : (lot + 88).toNat = lot.toNat + 88 := plus (by simp; omega)
  have l96 : (lot + 88 + Lot.lock).toNat = lot.toNat + 88 + 96 := by
    rw [plus (by rw [r88]; change _ + 96 < _; omega), r88]; rfl
  exact ⟨frame.r64 (.inr (by omega)) (by omega), written_.epoch_⟩

end PerpUpG0003.LpRecreate
