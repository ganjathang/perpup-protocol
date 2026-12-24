/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  A call to another program with any number of accounts, as the called program finds it. It says nothing about one
  program; the proofs about the handlers use it for every call to Core and Token that is no plain transfer.
-/
import PerpUpG0003.Steps

namespace PerpUpG0003.Orders

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps

/-- One account of a call: where it lies, whether the called program may write to it, whether it signs. -/
abbrev Seat := UInt64 × UInt8 × UInt8

/-- The accounts `l` of a call, described by entries from `m` on and by account infos from `i` on. -/
def Rows (u : SvmState) : UInt64 → UInt64 → List Seat → Prop
  | _, _, [] => True
  | m, i, a :: r => (Entry u m (a.1 + 8) a.2.1 a.2.2 ∧ u.readU64 (i + 8) = a.1 + 72) ∧ Rows u (m + 16) (i + 56) r

theorem rows_keep {A : Nat → Prop} {s t : SvmState} (c : Touched A s t) : ∀ (l : List Seat) {m i : UInt64}, Rows s m i l →
    m.toNat + 16 * l.length < 2 ^ 64 → i.toNat + 56 * l.length < 2 ^ 64 → (∀ x, A x → x < m.toNat ∨ m.toNat + 16 * l.length ≤ x) →
    (∀ x, A x → x < i.toNat ∨ i.toNat + 56 * l.length ≤ x) → Rows t m i l
  | [], _, _, _, _, _, _, _ => trivial
  | a :: r, m, i, h, h1, h2, h3, h4 => by
    simp only [List.length_cons] at h1 h2 h3 h4
    have em : (m + 16).toNat = m.toNat + 16 := plus (by simp; omega)
    have ei : (i + 56).toNat = i.toNat + 56 := plus (by simp; omega)
    have e8 : (i + 8).toNat = i.toNat + 8 := plus (by simp; omega)
    exact ⟨⟨h.1.1.keep c (by omega) (fun x z => by have := h3 x z; omega), c.word h.1.2 (by omega) (fun x z => by have := h4 x z; omega)⟩,
      rows_keep c r h.2 (by omega) (by omega) (fun x z => by have := h3 x z; omega) (fun x z => by have := h4 x z; omega)⟩

theorem rows_add {u : SvmState} {a : Seat} : ∀ (l : List Seat) {m i m' i' : UInt64}, Rows u m i l → m.toNat + 16 * l.length < 2 ^ 64 →
    i.toNat + 56 * l.length < 2 ^ 64 → m'.toNat = m.toNat + 16 * l.length → i'.toNat = i.toNat + 56 * l.length →
    Entry u m' (a.1 + 8) a.2.1 a.2.2 → u.readU64 (i' + 8) = a.1 + 72 → Rows u m i (l ++ [a])
  | [], m, i, m', i', _, _, _, e1, e2, h3, h4 => by
    obtain rfl : m' = m := UInt64.toNat_inj.mp (by simpa using e1)
    obtain rfl : i' = i := UInt64.toNat_inj.mp (by simpa using e2)
    exact ⟨⟨h3, h4⟩, trivial⟩
  | b :: r, m, i, m', i', h, h1, h2, e1, e2, h3, h4 => by
    simp only [List.length_cons] at h1 h2 e1 e2
    have em : (m + 16).toNat = m.toNat + 16 := plus (by simp; omega)
    have ei : (i + 56).toNat = i.toNat + 56 := plus (by simp; omega)
    exact ⟨h.1, rows_add r h.2 (by omega) (by omega) (by omega) (by omega) h3 h4⟩

/-- What the called program reads for one account. -/
def seen (a : Seat) : CpiAccountMeta := ⟨a.1 + 8, a.2.1 != 0, a.2.2 != 0⟩

theorem rows_metas {u : SvmState} : ∀ (l : List Seat) {m i : UInt64}, Rows u m i l → decodeCpiMetas u.mem m l.length = l.map seen
  | [], _, _, _ => rfl
  | a :: r, m, i, h => by
    have q : memReadU64 u.mem m = u.readU64 m := rfl
    simp only [List.length_cons, decodeCpiMetas, List.map_cons, rows_metas r h.2, q, h.1.1.1, h.1.1.2.1, h.1.1.2.2, seen]

theorem rows_infos {u : SvmState} : ∀ (l : List Seat) {m i : UInt64}, Rows u m i l → i.toNat + 56 * l.length < 2 ^ 64 →
    ∀ info ∈ decodeCpiInfos u.mem i l.length, ∃ a ∈ l, info.lamportsPtr = a.1 + 72 ∧ i.toNat ≤ info.infoPtr.toNat ∧ info.infoPtr.toNat + 56 ≤ i.toNat + 56 * l.length
  | [], _, _, _, _, _, k => by cases k
  | a :: r, m, i, h, h2, info, k => by
    simp only [List.length_cons] at h2 k ⊢
    have ei : (i + 56).toNat = i.toNat + 56 := plus (by simp; omega)
    simp only [decodeCpiInfos, List.mem_cons] at k
    rcases k with rfl | k
    · exact ⟨a, List.mem_cons_self .., h.1.2, Nat.le_refl _, by dsimp only; omega⟩
    · obtain ⟨b, m1, m2, m3, m4⟩ := rows_infos r h.2 (by omega) info k
      exact ⟨b, List.mem_cons_of_mem _ m1, m2, by omega, by omega⟩

/-- The accounts `l` written so far into a block at `b`, whose account infos begin at `i` and end before `n`. -/
structure Filled (s u : SvmState) (b i : UInt64) (n : Nat) (l : List Seat) : Prop where
  rows : Rows u (b + 40) (b + i) l
  only : Touched (fun x => b.toNat + 40 ≤ x ∧ x < b.toNat + n) s u

theorem Filled.start {s : SvmState} {b i : UInt64} {n : Nat} : Filled s s b i n [] := ⟨trivial, fun _ _ => rfl, rfl, rfl⟩

theorem Filled.add {s u v w : SvmState} {b i j k a a' : UInt64} {n c : Nat} {l : List Seat} {x y : UInt8} {o p : Unit} (f : Filled s u b i n l)
    (h1 : writeMeta (b + j) a x y u = .ok o v) (h2 : writeAccountInfo (b + k) a v = .ok p w) (e : a = a') (len : l.length = c)
    (c : j.toNat = 40 + 16 * c ∧ k.toNat = i.toNat + 56 * c ∧ 40 + 16 * (c + 1) ≤ i.toNat ∧ i.toNat + 56 * (c + 1) ≤ n)
    (z : b.toNat + n < 2 ^ 64) : Filled s w b i n (l ++ [(a', x, y)]) := by
  subst e len
  obtain ⟨c1, c2, c3, c4⟩ := c
  obtain ⟨e1, e2, t⟩ := seat_ok (n := n) h1 h2 (by omega) z
  have b40 : (b + 40).toNat = b.toNat + 40 := plus (n := 40) (by simp; omega)
  have bi : (b + i).toNat = b.toNat + i.toNat := plus (by omega)
  have bj : (b + j).toNat = b.toNat + j.toNat := plus (by omega)
  have bk : (b + k).toNat = b.toNat + k.toNat := plus (by omega)
  refine ⟨rows_add (a := (a, x, y)) l (rows_keep t l f.rows (by omega) (by omega) (fun x h => by omega) (fun x h => by omega)) (by omega) (by omega) (by omega) (by omega) e1 e2, ?_⟩
  have q := f.only.trans t
  exact ⟨fun x h => q.mem x (by omega), q.sp, q.calls⟩

/-- A word outside the block is as before. -/
theorem Filled.word {s u : SvmState} {b i p : UInt64} {n : Nat} {l : List Seat} (f : Filled s u b i n l) (h : b.toNat + n ≤ p.toNat) (k : p.toNat + 8 ≤ 2 ^ 64) :
    u.readU64 p = s.readU64 p := read64_same k fun x h1 _ => f.only.mem x (by omega)

/-! ### Orders -/

/-- An order to another program: its accounts, the number of the instruction, and the amount if it takes one. -/
structure Order where
  program : UInt64
  accounts : List Seat
  op : UInt8
  amount : Option UInt64

/-- The call `inv`, made with the memory `m`, is exactly this order. -/
def Placed (o : Order) (m : UInt64 → UInt8) (inv : CpiInvocation) : Prop :=
  inv.progKeyPtr = o.program + 8 ∧ inv.metasLen.toNat = o.accounts.length ∧ decodeCpiMetas m inv.metasPtr o.accounts.length = o.accounts.map seen ∧
    m inv.dataPtr = o.op ∧ (match o.amount with
      | none => inv.dataLen = 1
      | some v => inv.dataLen = 9 ∧ memReadU64 m (inv.dataPtr + 1) = v) ∧ InfosOf (o.accounts.map Prod.fst) inv

/-- The call of an order names its writable accounts as `s` has them, if the memory of the call holds their keys as `s`
    does. -/
theorem names_of {s : SvmState} {o : Order} {m : UInt64 → UInt8} {inv : CpiInvocation} (placed : Placed o m inv)
    (same : ∀ a ∈ o.accounts, a.2.1 ≠ 0 → memReadPubkey m (a.1 + 8) = readPubkey s (a.1 + 8)) : NamesInput s m inv := by
  obtain ⟨-, len, metas, -⟩ := placed
  intro meta' member writable
  rw [len, metas] at member
  obtain ⟨a, inside, rfl⟩ := List.mem_map.mp member
  exact same a inside (by simpa [seen] using writable)

/-- The instruction data behind the accounts, and the head of the call. -/
theorem data_nine {b d d1 key list n amount : UInt64} {op : UInt8} {v : Unit} {s t : SvmState} (c : 40 ≤ d.toNat ∧ d1.toNat = d.toNat + 1) (w : b.toNat + d.toNat + 9 < 2 ^ 64)
    (h : writeInstruction b key list n (b + d) 9 ((s.writeU8 (b + d) op).writeU64 (b + d1) amount) = .ok v t) :
    Head t b key list n (b + d) 9 ∧ t.mem (b + d) = op ∧ t.readU64 (b + d + 1) = amount ∧
      Touched (fun x => x < b.toNat + 40 ∧ b.toNat ≤ x ∨ b.toNat + d.toNat ≤ x ∧ x < b.toNat + d.toNat + 9) s t := by
  have b0 : (b + d).toNat = b.toNat + d.toNat := plus (by omega)
  have b1 : (b + d1).toNat = b.toNat + d1.toNat := plus (by omega)
  have q1 : b + d + 1 = b + d1 := UInt64.toNat_inj.mp (by rw [plus (by simp; omega), b0, b1]; simp; omega)
  obtain ⟨hd, w3⟩ := head_ok h (by omega)
  have w1 := wrote8 s (p := b + d) (v := op)
  have w2 := wrote64 (s.writeU8 (b + d) op) (p := b + d1) (v := amount) (by omega)
  refine ⟨hd, ?_, ?_, fun x k => ?_, w3.sp, w3.calls⟩
  · refine (w3.mem _ (by omega)).trans ((w2.mem _ (by omega)).trans ?_); simp [SvmState.writeU8]
  · rw [q1, w3.r64 (by omega) (by omega), SvmState.readU64_writeU64_same]
  · exact (w3.mem _ (by omega)).trans ((w2.mem _ (by omega)).trans (w1.mem _ (by omega)))

/-- The account infos of an order stand for its accounts, and the list of them lies on the stack. -/
theorem rows_listing {u : SvmState} {b i n seeds q : UInt64} {l : List Seat} (rows : Rows u (b + 40) (b + i) l) (hn : n.toNat = l.length)
    (k : (b + i).toNat + 56 * l.length ≤ ACC_MEM_LO.toNat) (high : ∀ a ∈ l, ACC_MEM_LO.toNat ≤ a.1.toNat ∧ a.1.toNat < 2 ^ 62) :
    Listing (fun y => y ∈ l.map Prod.fst) (callOf u b (b + i) n seeds q) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  intro info m
  change info ∈ decodeCpiInfos u.mem (b + i) n.toNat at m
  rw [hn] at m
  obtain ⟨a, m1, m2, -, m4⟩ := rows_infos _ rows (by omega) info m
  exact ⟨by omega, a.1, (high a m1).1, (high a m1).2, m2, List.mem_map.mpr ⟨a, m1, rfl⟩⟩

/-- The accounts of the order are each the account at `x` or lie apart from it. -/
def Beside (o : Order) (x : UInt64) : Prop := ∀ a ∈ o.accounts, Aside a.1 x

/-- The order leaves alone the accounts of this program (the ones it owns, the called program not being this one), under
    `Shields`, and, under `AddressesKept`, the key of every account named there, if the accounts of the order are that
    account or lie apart from it (`Beside`). -/
def Spares (o : Order) (s t : SvmState) : Prop :=
  (∀ (key : Pubkey) (x : UInt64), t.cpiHandler = s.cpiHandler → Shields s key x → ACC_MEM_LO.toNat ≤ x.toNat ∧ x.toNat < 2 ^ 62 → Beside o x →
    Near s o.program → readPubkey s (x + 40) = key → readPubkey s (o.program + 8) ≠ key → Kept x s t) ∧
  ∀ (accounts : UInt64 → Prop) (x : UInt64), t.cpiHandler = s.cpiHandler → AddressesKept s accounts → accounts x →
    ACC_MEM_LO.toNat ≤ x.toNat ∧ x.toNat < 2 ^ 62 → Beside o x → readPubkey t (x + 8) = readPubkey s (x + 8)

/-- What one order spares, an order to the same program with more accounts spares. -/
theorem Spares.mono {o p : Order} {s t : SvmState} (h : Spares o s t) (program : p.program = o.program) (more : ∀ a ∈ o.accounts, a ∈ p.accounts) :
    Spares p s t :=
  ⟨fun key x e sh big bx near own other => h.1 key x e sh big (fun a m => bx a (more a m)) (program ▸ near) own (program ▸ other),
    fun accounts x e keys named big bx => h.2 accounts x e keys named big fun a m => bx a (more a m)⟩

/-- **An order goes out as it stands in the block**, once, and the part of the stack in use keeps its bytes. `c` is
    anything that holds of this order in a memory in which the accounts are those of `s`. -/
theorem sent_as {s u : SvmState} {b i d n len seeds q : UInt64} {size : Nat} {o : Order} {c : Calls} (us : Uses size s u) (e : b.toNat + size = s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (rows : Rows u (b + 40) (b + i) o.accounts) (hd : Head u b (o.program + 8) (b + 40) n (b + d) len)
    (hn : n.toNat = o.accounts.length) (op : u.mem (b + d) = o.op)
    (am : match o.amount with | none => len = 1 | some v => len = 9 ∧ u.readU64 (b + d + 1) = v) (room : i.toNat + 56 * o.accounts.length ≤ size)
    (high : ∀ a ∈ o.accounts, ACC_MEM_LO.toNat ≤ a.1.toNat ∧ a.1.toNat < 2 ^ 62) (seen : ∀ m i, Unwritten s m → Placed o m i → c m i) :
    Runs [c] (fun t => Ran size s t ∧ Spares o s t) (sysInvokeSignedC b (b + i) n seeds q >>= fun rc => SolanaM.require (rc == 0) rc) u := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  obtain ⟨h1, h2, h3, h4, h5⟩ := hd
  have bi : (b + i).toNat = b.toNat + i.toNat := plus (by omega)
  refine ⟨.call (seen _ _ us.mem ⟨h1, (congrArg UInt64.toNat h3).trans hn, ?_, (congrArg u.mem h4).trans op, ?_, ?_⟩) (fun rc t _ n => ⟨quiet _ _, rc, t, ?_⟩) fun _ _ _ _ => .quiet (quiet _ _), ?_⟩
  · exact (congrArg (fun q => decodeCpiMetas u.mem q o.accounts.length) h2).trans (rows_metas _ rows)
  · revert am
    cases o.amount with
    | none => exact fun am => h5.trans am
    | some v => exact fun am => ⟨h5.trans am.1, (congrArg (fun q => u.readU64 (q + 1)) h4).trans am.2⟩
  · intro info m
    change info ∈ decodeCpiInfos u.mem (b + i) n.toNat at m
    rw [hn] at m
    obtain ⟨a, m1, m2, -, -⟩ := rows_infos _ rows (by omega) info m
    exact ⟨a.1, List.mem_map.mpr ⟨a, m1, rfl⟩, m2⟩
  · rw [beq_false_of_ne n]; rfl
  · intro _ t run
    obtain ⟨rc, t', call, z0⟩ := bind_ok.mp run
    obtain ⟨z, rfl⟩ := require_ok.mp z0
    obtain ⟨-, sp⟩ := call_recorded call (eq_of_beq z)
    refine ⟨⟨fun x k l => (call_keeps call l fun info m => ?_).trans (us.mem x k), by rw [sp]; exact us.low, by rw [sp]; exact us.room⟩, ?_⟩
    case refine_2 =>
      have listed (x : UInt64) (bx : Beside o x) : Listing (fun y => Aside y x) (callOf u b (b + i) n seeds q) :=
        (rows_listing rows hn (by have := us.low; omega) high).mono fun y m => by
          obtain ⟨a, m1, rfl⟩ := List.mem_map.mp m
          exact bx a m1
      refine ⟨fun key x handler sh big bx on own other => ?_, fun accounts x handler keys named big bx => ?_⟩
      case refine_2 =>
        have e8 : (x + 8).toNat = x.toNat + 8 := plus (by simp; omega)
        have hu : u.cpiHandler = s.cpiHandler := (call_handler call).symm.trans handler
        exact key_same (by omega) fun a l r =>
          (call_same call ((keys.of hu) _ _ x named big.1 big.2 (passed_run call (listed x bx) fun _ z => z) a (by omega) (by omega))).trans
            (us.mem a (by omega))
      have o1 := on.1; have o2 := on.2
      have e40 : (x + 40).toNat = x.toNat + 40 := plus (by simp; omega)
      have e8 : (o.program + 8).toNat = o.program.toNat + 8 := plus (by simp; omega)
      have hu : u.cpiHandler = s.cpiHandler := (call_handler call).symm.trans handler
      have before : Kept x s u := ⟨fun a ha => us.mem a (by have := ha.1; omega), hu⟩
      refine before.trans (call_shields call (sh.of hu) ?_ ?_ (listed x bx))
      · exact (us.key (by omega) (by omega)).trans own
      · rw [show (callOf u b (b + i) n seeds q).progKeyPtr = o.program + 8 from h1, us.key (p := o.program + 8) (by omega) (by omega)]
        exact other
    change info ∈ decodeCpiInfos u.mem (b + i) n.toNat at m
    rw [hn] at m
    obtain ⟨a, m1, m2, m3, m4⟩ := rows_infos _ rows (by omega) info m
    have up := high a m1
    have e72 : (a.1 + 72).toNat = a.1.toNat + 72 := plus (by simp; omega)
    rw [m2]
    omega

/-- **An order goes out as it stands in the block**, once, and the part of the stack in use keeps its bytes. -/
theorem sent_full {s u : SvmState} {b i d n len seeds q : UInt64} {size : Nat} {o : Order} (us : Uses size s u) (e : b.toNat + size = s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (rows : Rows u (b + 40) (b + i) o.accounts) (hd : Head u b (o.program + 8) (b + 40) n (b + d) len)
    (hn : n.toNat = o.accounts.length) (op : u.mem (b + d) = o.op)
    (am : match o.amount with | none => len = 1 | some v => len = 9 ∧ u.readU64 (b + d + 1) = v) (room : i.toNat + 56 * o.accounts.length ≤ size)
    (high : ∀ a ∈ o.accounts, ACC_MEM_LO.toNat ≤ a.1.toNat ∧ a.1.toNat < 2 ^ 62) :
    Runs [Placed o] (fun t => Ran size s t ∧ Spares o s t) (sysInvokeSignedC b (b + i) n seeds q >>= fun rc => SolanaM.require (rc == 0) rc) u :=
  sent_as us e top rows hd hn op am room high fun _ _ _ p => p

theorem sent {s u : SvmState} {b i d n len seeds q : UInt64} {size : Nat} {o : Order} (us : Uses size s u) (e : b.toNat + size = s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (rows : Rows u (b + 40) (b + i) o.accounts) (hd : Head u b (o.program + 8) (b + 40) n (b + d) len)
    (hn : n.toNat = o.accounts.length) (op : u.mem (b + d) = o.op)
    (am : match o.amount with | none => len = 1 | some v => len = 9 ∧ u.readU64 (b + d + 1) = v) (room : i.toNat + 56 * o.accounts.length ≤ size)
    (high : ∀ a ∈ o.accounts, ACC_MEM_LO.toNat ≤ a.1.toNat ∧ a.1.toNat < 2 ^ 62) :
    Runs [Placed o] (Ran size s) (sysInvokeSignedC b (b + i) n seeds q >>= fun rc => SolanaM.require (rc == 0) rc) u :=
  have h := sent_full us e top rows hd hn op am room high
  ⟨h.1, fun a t r => (h.2 a t r).1⟩

/-- The order `o` as the last thing that happened between `s` and `t`: it went out from a state `u`, which differs from
    `s` only below the stack that was then in use, and the call succeeded. -/
def Called (o : Order) (size : Nat) (s t : SvmState) : Prop :=
  ∃ (u : SvmState) (ix infos n seeds k : UInt64), Uses size s u ∧ Placed o u.mem (callOf u ix infos n seeds k) ∧
    Listing (fun y => y ∈ o.accounts.map Prod.fst) (callOf u ix infos n seeds k) ∧ sysInvokeSignedC ix infos n seeds k u = .ok 0 t

/-- As `sent_full`, keeping the state in which the order went out. -/
theorem sent_called {s u : SvmState} {b i d n len seeds q : UInt64} {size : Nat} {o : Order} (us : Uses size s u) (e : b.toNat + size = s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (rows : Rows u (b + 40) (b + i) o.accounts) (hd : Head u b (o.program + 8) (b + 40) n (b + d) len)
    (hn : n.toNat = o.accounts.length) (op : u.mem (b + d) = o.op)
    (am : match o.amount with | none => len = 1 | some v => len = 9 ∧ u.readU64 (b + d + 1) = v) (room : i.toNat + 56 * o.accounts.length ≤ size)
    (high : ∀ a ∈ o.accounts, ACC_MEM_LO.toNat ≤ a.1.toNat ∧ a.1.toNat < 2 ^ 62) :
    Runs [Placed o] (fun t => Ran size s t ∧ Spares o s t ∧ Called o size s t)
      (sysInvokeSignedC b (b + i) n seeds q >>= fun rc => SolanaM.require (rc == 0) rc) u := by
  have h := sent_full (q := q) (seeds := seeds) us e top rows hd hn op am room high
  refine ⟨h.1, fun a t run => ⟨(h.2 a t run).1, (h.2 a t run).2, ?_⟩⟩
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  obtain ⟨h1, h2, h3, h4, h5⟩ := hd
  have bi : (b + i).toNat = b.toNat + i.toNat := plus (by omega)
  obtain ⟨rc, t', call, z0⟩ := bind_ok.mp run
  obtain ⟨z, rfl⟩ := require_ok.mp z0
  obtain rfl : rc = 0 := eq_of_beq z
  refine ⟨u, b, b + i, n, seeds, q, us, ⟨h1, (congrArg UInt64.toNat h3).trans hn, ?_, (congrArg u.mem h4).trans op, ?_, ?_⟩,
    rows_listing rows hn (by have := us.low; omega) high, call⟩
  · exact (congrArg (fun q => decodeCpiMetas u.mem q o.accounts.length) h2).trans (rows_metas _ rows)
  · revert am
    cases o.amount with
    | none => exact fun am => h5.trans am
    | some v => exact fun am => ⟨h5.trans am.1, (congrArg (fun q => u.readU64 (q + 1)) h4).trans am.2⟩
  · intro info m
    change info ∈ decodeCpiInfos u.mem (b + i) n.toNat at m
    rw [hn] at m
    obtain ⟨a, m1, m2, -, -⟩ := rows_infos _ rows (by omega) info m
    exact ⟨a.1, List.mem_map.mpr ⟨a, m1, rfl⟩, m2⟩

/-- The whole of it: the accounts in the block, then the data and the head, then the seeds of the signer. -/
theorem ordered_as {s s0 s1 s2 u : SvmState} {b i d d1 n seeds q amount program : UInt64} {op : UInt8} {size p k : Nat} {l : List Seat} {v : Unit} {c' : Calls} (us : Uses size s s0)
    (e : b.toNat + size = s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (f : Filled s0 s1 b i d.toNat l)
    (h : writeInstruction b (program + 8) (b + 40) n (b + d) 9 ((s1.writeU8 (b + d) op).writeU64 (b + d1) amount) = .ok v s2) (w : Wrote (b.toNat + p) 144 s2 u)
    (len : l.length = k) (c : d1.toNat = d.toNat + 1 ∧ n.toNat = k ∧ 40 + 16 * k ≤ i.toNat ∧ i.toNat + 56 * k ≤ d.toNat ∧ d.toNat + 9 ≤ p ∧ p + 144 ≤ size)
    (high : ∀ a ∈ l, ACC_MEM_LO.toNat ≤ a.1.toNat ∧ a.1.toNat < 2 ^ 62) (seen : ∀ m i, Unwritten s m → Placed ⟨program, l, op, some amount⟩ m i → c' m i) :
    Runs [c'] (fun t => Ran size s t ∧ Spares ⟨program, l, op, some amount⟩ s t) (sysInvokeSignedC b (b + i) n seeds q >>= fun rc => SolanaM.require (rc == 0) rc) u := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  subst len
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := c
  obtain ⟨hd, d8, d64, t1⟩ := data_nine (by omega) (by omega) h
  have b40 : (b + 40).toNat = b.toNat + 40 := plus (n := 40) (by simp; omega)
  have bi : (b + i).toNat = b.toNat + i.toNat := plus (by omega)
  have b0 : (b + d).toNat = b.toNat + d.toNat := plus (by omega)
  have b1 : (b + d + 1).toNat = b.toNat + d.toNat + 1 := by rw [plus (by simp; omega), b0]; rfl
  have t2 := w.touched
  have all := (f.only.trans t1).trans t2
  have use : Uses size s u := ⟨fun x k => (all.mem x (by omega)).trans (us.mem x k), by rw [all.sp]; exact us.low, by rw [all.sp]; exact us.room, all.calls.trans us.calls⟩
  exact sent_as (o := ⟨program, l, op, some amount⟩) use e top
    (rows_keep t2 l (rows_keep t1 l f.rows (by omega) (by omega) (fun x h => by omega) (fun x h => by omega)) (by omega) (by omega) (fun x h => by omega) (fun x h => by omega))
    (hd.keep t2 (by omega) (fun x h => by omega)) c2 ((t2.mem _ (by omega)).trans d8) ⟨rfl, t2.word d64 (by omega) (fun x h => by omega)⟩ (by dsimp only; omega) high seen

/-- The whole of it: the accounts in the block, then the data and the head, then the seeds of the signer. -/
theorem ordered_full {s s0 s1 s2 u : SvmState} {b i d d1 n seeds q amount program : UInt64} {op : UInt8} {size p k : Nat} {l : List Seat} {v : Unit} (us : Uses size s s0)
    (e : b.toNat + size = s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (f : Filled s0 s1 b i d.toNat l)
    (h : writeInstruction b (program + 8) (b + 40) n (b + d) 9 ((s1.writeU8 (b + d) op).writeU64 (b + d1) amount) = .ok v s2) (w : Wrote (b.toNat + p) 144 s2 u)
    (len : l.length = k) (c : d1.toNat = d.toNat + 1 ∧ n.toNat = k ∧ 40 + 16 * k ≤ i.toNat ∧ i.toNat + 56 * k ≤ d.toNat ∧ d.toNat + 9 ≤ p ∧ p + 144 ≤ size)
    (high : ∀ a ∈ l, ACC_MEM_LO.toNat ≤ a.1.toNat ∧ a.1.toNat < 2 ^ 62) :
    Runs [Placed ⟨program, l, op, some amount⟩] (fun t => Ran size s t ∧ Spares ⟨program, l, op, some amount⟩ s t) (sysInvokeSignedC b (b + i) n seeds q >>= fun rc => SolanaM.require (rc == 0) rc) u :=
  ordered_as us e top f h w len c high fun _ _ _ p => p

/-- As `ordered_full`, keeping the state in which the order went out. -/
theorem ordered_called {s s0 s1 s2 u : SvmState} {b i d d1 n seeds q amount program : UInt64} {op : UInt8} {size p k : Nat} {l : List Seat} {v : Unit} (us : Uses size s s0)
    (e : b.toNat + size = s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (f : Filled s0 s1 b i d.toNat l)
    (h : writeInstruction b (program + 8) (b + 40) n (b + d) 9 ((s1.writeU8 (b + d) op).writeU64 (b + d1) amount) = .ok v s2) (w : Wrote (b.toNat + p) 144 s2 u)
    (len : l.length = k) (c : d1.toNat = d.toNat + 1 ∧ n.toNat = k ∧ 40 + 16 * k ≤ i.toNat ∧ i.toNat + 56 * k ≤ d.toNat ∧ d.toNat + 9 ≤ p ∧ p + 144 ≤ size)
    (high : ∀ a ∈ l, ACC_MEM_LO.toNat ≤ a.1.toNat ∧ a.1.toNat < 2 ^ 62) :
    Runs [Placed ⟨program, l, op, some amount⟩] (fun t => Ran size s t ∧ Spares ⟨program, l, op, some amount⟩ s t ∧ Called ⟨program, l, op, some amount⟩ size s t) (sysInvokeSignedC b (b + i) n seeds q >>= fun rc => SolanaM.require (rc == 0) rc) u := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  subst len
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := c
  obtain ⟨hd, d8, d64, t1⟩ := data_nine (by omega) (by omega) h
  have b40 : (b + 40).toNat = b.toNat + 40 := plus (n := 40) (by simp; omega)
  have bi : (b + i).toNat = b.toNat + i.toNat := plus (by omega)
  have b0 : (b + d).toNat = b.toNat + d.toNat := plus (by omega)
  have b1 : (b + d + 1).toNat = b.toNat + d.toNat + 1 := by rw [plus (by simp; omega), b0]; rfl
  have t2 := w.touched
  have all := (f.only.trans t1).trans t2
  have use : Uses size s u := ⟨fun x k => (all.mem x (by omega)).trans (us.mem x k), by rw [all.sp]; exact us.low, by rw [all.sp]; exact us.room, all.calls.trans us.calls⟩
  exact sent_called use e top
    (rows_keep t2 l (rows_keep t1 l f.rows (by omega) (by omega) (fun x h => by omega) (fun x h => by omega)) (by omega) (by omega) (fun x h => by omega) (fun x h => by omega))
    (hd.keep t2 (by omega) (fun x h => by omega)) c2 ((t2.mem _ (by omega)).trans d8) ⟨rfl, t2.word d64 (by omega) (fun x h => by omega)⟩ (by dsimp only; omega) high
theorem ordered {s s0 s1 s2 u : SvmState} {b i d d1 n seeds q amount program : UInt64} {op : UInt8} {size p k : Nat} {l : List Seat} {v : Unit} (us : Uses size s s0)
    (e : b.toNat + size = s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (f : Filled s0 s1 b i d.toNat l)
    (h : writeInstruction b (program + 8) (b + 40) n (b + d) 9 ((s1.writeU8 (b + d) op).writeU64 (b + d1) amount) = .ok v s2) (w : Wrote (b.toNat + p) 144 s2 u)
    (len : l.length = k) (c : d1.toNat = d.toNat + 1 ∧ n.toNat = k ∧ 40 + 16 * k ≤ i.toNat ∧ i.toNat + 56 * k ≤ d.toNat ∧ d.toNat + 9 ≤ p ∧ p + 144 ≤ size)
    (high : ∀ a ∈ l, ACC_MEM_LO.toNat ≤ a.1.toNat ∧ a.1.toNat < 2 ^ 62) :
    Runs [Placed ⟨program, l, op, some amount⟩] (Ran size s) (sysInvokeSignedC b (b + i) n seeds q >>= fun rc => SolanaM.require (rc == 0) rc) u :=
  have z := ordered_full us e top f h w len c high
  ⟨z.1, fun a t r => (z.2 a t r).1⟩

end PerpUpG0003.Orders
