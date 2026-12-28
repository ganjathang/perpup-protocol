/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What the proofs about the handlers share about their calls to other programs: which bytes of which accounts a call leaves
  alone, and what of the accounts stays as it was between the calls of an instruction. Which accounts a call may write is a
  parameter of every lemma (`W`).
-/
import PerpUpG0003.Orders
import PerpUpG0003.Payment
import PerpUpG0004.CallFrame

set_option autoImplicit false

namespace PerpUpG0004.CallRules

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment
open PerpUpG0004.CallFrame (Housed Slots Lengths Sized housed_slots sized_fits call_housed Fits Spaced call_outside LockMark Plain Harmless)

/-! ### What a call leaves alone

  Nothing is assumed about what a called program writes: a successful call changes bytes only inside the windows that the
  runtime gives it (`CallFrame.call_outside`). What stays is a premise about the layout and the lengths of the accounts
  (`Fenced`) and one about their keys (`Unwritten`). -/

/-- The bytes of the address of the account at `y`. -/
def AddressOf (y a : UInt64) : Prop := y.toNat + 8 ≤ a.toNat ∧ a.toNat < y.toNat + 40

/-- For some `room`, the accounts of `K` are `Housed`: they lie beside each other, and the state records their lengths. -/
def Fenced (K : UInt64 → Prop) (s : SvmState) : Prop := ∃ room : UInt64 → Nat, Housed room K s

/-- Steps that write below the accounts only. -/
theorem Fenced.low {K : UInt64 → Prop} {s t : SvmState} (h : Fenced K s) (e : settingOf t = settingOf s)
    (mem : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → t.mem a = s.mem a) : Fenced K t := by
  obtain ⟨room, housed⟩ := h
  exact ⟨room, housed.low e mem⟩

theorem fenced_call {K : UInt64 → Prop} {ix infos n seeds q rc : UInt64} {u t : SvmState}
    (run : sysInvokeSignedC ix infos n seeds q u = .ok rc t) (listing : Listing K (callOf u ix infos n seeds q))
        (h : Fenced K u) : Fenced K t := by
  obtain ⟨room, housed⟩ := h
  exact ⟨room, call_housed run listing (fun _ m => m) housed⟩

/-- The account at `x` is one of `K`, these are `Fenced`, and the key of `x` is none of the keys of the accounts of `W`,
    which are those that the calls may write. The account may well be named by the calls as read only. -/
structure Unwritten (K W : UInt64 → Prop) (s : SvmState) (x : UInt64) : Prop where
  fence : Fenced K s
  mine : K x
  accounts : ∀ y, K y → Account y
  listed : ∀ y, W y → K y
  other : ∀ y, W y → readPubkey s (x + 8) ≠ readPubkey s (y + 8)

theorem Unwritten.account {K W : UInt64 → Prop} {s : SvmState} {x : UInt64} (h : Unwritten K W s x) : Account x := h.accounts x h.mine

/-- No other program changed the bytes `Inside` the account at `x`: its header without the lamports, and the first 4,104
    bytes of data. The called programs and the recorded lengths are the same. -/
structure Stays (x : UInt64) (s t : SvmState) : Prop where
  mem : ∀ a : UInt64, Inside x a → t.mem a = s.mem a
  setting : settingOf t = settingOf s

/-- From `s` to `t` every unwritten account keeps its bytes. -/
def Holds (K W : UInt64 → Prop) (s t : SvmState) : Prop :=
  ∀ x, Unwritten K W s x → Stays x s t ∧ Unwritten K W t x

theorem Holds.refl (K W : UInt64 → Prop) (s : SvmState) : Holds K W s s := fun _ h => ⟨⟨fun _ _ => rfl, rfl⟩, h⟩

theorem Holds.trans {K W : UInt64 → Prop} {s t u : SvmState} (a : Holds K W s t) (b : Holds K W t u) : Holds K W s u := fun x h =>
  let p := a x h
  let q := b x p.2
  ⟨⟨fun y r => (q.1.mem y r).trans (p.1.mem y r), q.1.setting.trans p.1.setting⟩, q.2⟩

theorem address_same {s t : SvmState} {y : UInt64} (acc : Account y) (same : ∀ a, AddressOf y a → t.mem a = s.mem a) :
    readPubkey t (y + 8) = readPubkey s (y + 8) := by
  have big := acc.2
  have e8 : (y + 8).toNat = y.toNat + 8 := plus (by simp; omega)
  exact key_same (by omega) fun a l r => same a ⟨by omega, by omega⟩

/-- The accounts are still `Fenced`, and at the same addresses. -/
theorem Unwritten.moved {K W : UInt64 → Prop} {s t : SvmState} {x : UInt64} (h : Unwritten K W s x) (fence : Fenced K t)
    (same : ∀ y, K y → ∀ a, AddressOf y a → t.mem a = s.mem a) : Unwritten K W t x := by
  have key (y : UInt64) (m : K y) := address_same (h.accounts y m) (same y m)
  exact ⟨fence, h.mine, h.accounts, h.listed, fun y m => by rw [key x h.mine, key y (h.listed y m)]; exact h.other y m⟩

/-- Steps that leave the accounts as they are. -/
theorem holds_low {K W : UInt64 → Prop} {s t : SvmState} (e : settingOf t = settingOf s)
    (mem : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → t.mem a = s.mem a) : Holds K W s t := fun x h => by
  have x1 := h.account.1
  exact ⟨⟨fun a ha => mem a (by have := ha.1; omega), e⟩,
    h.moved (h.fence.low e mem) fun y m a r => mem a (by have := (h.accounts y m).1; have := r.1; omega)⟩

theorem holds_uses {K W : UInt64 → Prop} {k : Nat} {s t : SvmState} (u : Uses k s t) (e : settingOf t = settingOf s)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) : Holds K W s t := holds_low e fun a l => u.mem a (by omega)

theorem holds_wrote {K W : UInt64 → Prop} {a n : Nat} {s t : SvmState} (w : Wrote a n s t) (e : settingOf t = settingOf s)
    (l : a + n ≤ ACC_MEM_LO.toNat) : Holds K W s t := holds_low e fun x h => w.mem x (Or.inr (by omega))

/-- The accounts that the call names as writable are of `W`, each named by the key in its header. -/
def Writes (W : UInt64 → Prop) (m : UInt64 → UInt8) (inv : CpiInvocation) : Prop :=
  ∀ w ∈ decodeCpiMetas m inv.metasPtr inv.metasLen.toNat, w.isWritable = true → ∃ y, W y ∧ w.pubkeyPtr = y + 8

theorem asks_writes {W : UInt64 → Prop} {c : Transfer} {m : UInt64 → UInt8} {inv : CpiInvocation} (h : Asks c m inv) (w1 : W c.source)
    (w2 : W c.dest) : Writes W m inv := by
  obtain ⟨-, len, -, metas, -⟩ := h
  intro w mine writable
  rw [len, show (4 : UInt64).toNat = 4 from rfl, metas] at mine
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
  rcases mine with rfl | rfl | rfl | rfl
  · exact ⟨_, w1, rfl⟩
  · cases writable
  · exact ⟨_, w2, rfl⟩
  · cases writable

theorem placed_writes {W : UInt64 → Prop} {o : Order} {m : UInt64 → UInt8} {inv : CpiInvocation} (h : Placed o m inv)
    (w : ∀ a ∈ o.accounts, a.2.1 ≠ 0 → W a.1) : Writes W m inv := by
  obtain ⟨-, len, metas, -⟩ := h
  intro v mine writable
  rw [len, metas] at mine
  obtain ⟨a, m1, rfl⟩ := List.mem_map.mp mine
  exact ⟨a.1, w a m1 (by simpa [seen] using writable), rfl⟩

/-- A call keeps the address of every account of `K`. -/
theorem call_address {K : UInt64 → Prop} {ix infos n seeds q rc : UInt64} {u t : SvmState}
    (run : sysInvokeSignedC ix infos n seeds q u = .ok rc t) (listing : Listing K (callOf u ix infos n seeds q)) (fence : Fenced K u)
    {y : UInt64} (m : K y) (acc : Account y) {a : UInt64} (r : AddressOf y a) : t.mem a = u.mem a := by
  obtain ⟨room, housed⟩ := fence
  have r1 := r.1; have r2 := r.2
  refine call_outside run (sized_fits run listing fun y _ => housed.sized y) (by have := acc.1; omega) listing fun z _ mz _ => ?_
  obtain ⟨aside, ends⟩ := housed.beside z y mz m
  rcases aside with e | c | c
  · exact Or.inl (by rw [e]; omega)
  · exact Or.inr (by have := ends (by omega); omega)
  · exact Or.inl (by omega)

/-- **An account whose key no call names as writable keeps its protected bytes.** One successful call that is given accounts
    of `K` and names as writable accounts of `W` only: every account at `x` beside those of `K` keeps the bytes `Inside`
    it, if the call `Fits`. For an account that the call is given, this needs that its key is none of the keys of `W`, also
    where the call names it as read only. For any other account the keys do not matter. -/
theorem call_frame {room : UInt64 → Nat} {K W : UInt64 → Prop} {ix infos n seeds q rc x : UInt64} {u t : SvmState}
    (run : sysInvokeSignedC ix infos n seeds q u = .ok rc t)
    (fits : Fits room u.mem (callOf u ix infos n seeds q) (u.cpiHandler u.mem (callOf u ix infos n seeds q)).2)
    (listing : Listing K (callOf u ix infos n seeds q)) (writes : Writes W u.mem (callOf u ix infos n seeds q)) (ax : Account x)
    (beside : ∀ y, K y → CallFrame.Beside room y x) (other : K x → ∀ y, W y → readPubkey u (x + 8) ≠ readPubkey u (y + 8)) :
    CallFrame.Same x u t := by
  intro a ⟨w1, w2, _⟩
  refine call_outside run fits (by have := ax.1; omega) listing fun z _ mz named => ?_
  obtain ⟨aside, ends⟩ := beside z mz
  rcases aside with same | c | c
  · exfalso
    obtain ⟨w, mine, writable, eq⟩ := named
    obtain ⟨y, my, place⟩ := writes w mine writable
    rw [place, same] at eq
    exact other (same ▸ mz) y my ((memEq32_iff ..).mp eq)
  · exact Or.inr (Nat.le_trans (ends (by omega)) w1)
  · exact Or.inl (by omega)

/-- A call made after writing only to new stack, which may write accounts of `W` only. -/
theorem holds_call {ix infos n seeds q rc : UInt64} {K W : UInt64 → Prop} {k : Nat} {s u t : SvmState} (us : Uses k s u)
    (e : settingOf u = settingOf s)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (run : sysInvokeSignedC ix infos n seeds q u = .ok rc t)
    (listing : Listing K (callOf u ix infos n seeds q)) (writes : Writes W u.mem (callOf u ix infos n seeds q)) : Holds K W s t := by
  refine (holds_uses us e top).trans fun x h => ?_
  obtain ⟨room, housed⟩ := h.fence
  exact ⟨⟨call_frame run (sized_fits run listing fun y _ => housed.sized y) listing writes h.account
      (fun y m => housed.beside y x m h.mine) fun _ => h.other,
      call_setting run⟩, h.moved (fenced_call run listing h.fence) fun y m a r => call_address run listing h.fence m
          (h.accounts y m) r⟩

/-- From `s` to `t`: if the accounts of `K` are `Sized` for some `room`, every account beside them keeps the bytes `Inside`
    it. For one of `K` this needs that its key is none of the keys of the accounts of `W`. -/
def Frames (K W : UInt64 → Prop) (s t : SvmState) : Prop :=
  ∀ (room : UInt64 → Nat) (x : UInt64), (∀ y, K y → Sized room s y) → Account x → (∀ y, K y → CallFrame.Beside room y x) →
    (K x → ∀ y, W y → readPubkey s (x + 8) ≠ readPubkey s (y + 8)) → CallFrame.Same x s t

/-- `call_frame` for a call made after writing only to new stack. -/
theorem frames_call {ix infos n seeds q rc : UInt64} {K W : UInt64 → Prop} {k : Nat} {s u t : SvmState} (us : Uses k s u)
    (e : settingOf u = settingOf s)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (run : sysInvokeSignedC ix infos n seeds q u = .ok rc t)
    (listing : Listing K (callOf u ix infos n seeds q)) (writes : Writes W u.mem (callOf u ix infos n seeds q))
    (accounts : ∀ y, W y → Account y) : Frames K W s t := by
  intro room x sized ax beside other
  have key (y : UInt64) (ay : Account y) : readPubkey u (y + 8) = readPubkey s (y + 8) :=
    address_same ay fun a r => us.mem a (by have := ay.1; have := r.1; omega)
  have low : CallFrame.Same x s u := fun a h => us.mem a (by have := ax.1; have := h.1; omega)
  have fits := sized_fits run listing fun y ay m => (sized y m).low ay e fun a l => us.mem a (by omega)
  exact low.trans (call_frame run fits listing writes ax beside fun m y w => by
    rw [key x ax, key y (accounts y w)]; exact other m y w)

/-- What an order that went out says about the unwritten accounts. -/
theorem holds_called {o : Order} {K W : UInt64 → Prop} {size : Nat} {s t : SvmState} (c : Called o size s t)
    (e : settingOf t = settingOf s)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (sub : ∀ a ∈ o.accounts, K a.1) (writes : ∀ a ∈ o.accounts, a.2.1 ≠ 0 → W a.1) : Holds K W s t := by
  obtain ⟨u, ix, infos, n, seeds, q, us, placed, listing, run⟩ := c
  refine holds_call us ((call_setting run).symm.trans e) top run (listing.mono fun y m => ?_) (placed_writes placed writes)
  obtain ⟨a, m1, rfl⟩ := List.mem_map.mp m
  exact sub a m1

/-! ### The accounts of an instruction keep their addresses between the calls -/

/-- The accounts of the instruction at the positions `js`. -/
def At (s : SvmState) (arr : UInt64) (js : List UInt64) (y : UInt64) : Prop := ∃ j ∈ js, y = s.readU64 (arr + 8 * j)

/-- The call `c`, and at the moment it is made every account of `K` still has the address it had in `s`, if those accounts
    are `Fenced` in `s`. -/
def Stable (K : UInt64 → Prop) (s : SvmState) (c : Calls) : Calls := fun m i =>
  c m i ∧ (Fenced K s → ∀ y, K y → Account y → ∀ a, AddressOf y a → m a = s.mem a)

/-- If the accounts of `K` are `Housed` in `s`, they are in `t`, and none of them changed its address in between or became a lot
    or an epoch record, if no call makes it one (`Harmless`). The called programs and the recorded lengths are the same. -/
def Steady (K : UInt64 → Prop) (s t : SvmState) : Prop :=
  ∀ room : UInt64 → Nat, Housed room K s → Housed room K t ∧ (∀ y, K y → Account y → ∀ a, AddressOf y a → t.mem a = s.mem a) ∧
    settingOf t = settingOf s ∧ ∀ (W : Pubkey) (x : UInt64), K x → Harmless W K s x → Plain W s x → Plain W t x

theorem Steady.fenced {K : UInt64 → Prop} {s t : SvmState} (h : Steady K s t) (fence : Fenced K s) :
    Fenced K t ∧ ∀ y, K y → Account y → ∀ a, AddressOf y a → t.mem a = s.mem a := by
  obtain ⟨room, housed⟩ := fence
  exact ⟨⟨room, (h room housed).1⟩, (h room housed).2.1⟩

theorem Steady.refl (K : UInt64 → Prop) (s : SvmState) : Steady K s s := fun _ h => ⟨h, fun _ _ _ _ _ => rfl, rfl, fun _ _ _ _ p => p⟩

theorem Steady.trans {K : UInt64 → Prop} {s t u : SvmState} (a : Steady K s t) (b : Steady K t u) : Steady K s u := fun room k => by
  obtain ⟨h1, m1, e, p1⟩ := a room k
  obtain ⟨h2, m2, e', p2⟩ := b room h1
  exact ⟨h2, fun y hy acc a r => (m2 y hy acc a r).trans (m1 y hy acc a r), e'.trans e, fun W x m f p => p2 W x m (f.of e fun y hy =>
    address_same (k.accounts y hy) (m1 y hy (k.accounts y hy))) (p1 W x m f p)⟩

theorem steady_low {K : UInt64 → Prop} {s t : SvmState} (e : settingOf t = settingOf s)
    (mem : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → t.mem a = s.mem a) : Steady K s t := fun _ housed =>
  ⟨housed.low e mem, fun _ _ acc a r => mem a (by have := acc.1; have := r.1; omega), e, fun _ x m _ p =>
    p.low (housed.accounts x m) mem⟩

theorem steady_uses {K : UInt64 → Prop} {k : Nat} {s t : SvmState} (u : Uses k s t) (e : settingOf t = settingOf s)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) : Steady K s t := steady_low e fun a l => u.mem a (by omega)

/-- Steps that keep the addresses of the accounts, the lengths and owners in their headers, and the first word of their data. -/
theorem steady_ran {K : UInt64 → Prop} {s t : SvmState} (e : settingOf t = settingOf s)
    (keep : ∀ y, K y → Account y → ∀ a, AddressOf y a → t.mem a = s.mem a)
    (lens : ∀ y, K y → Account y → t.readU64 (y + 80) = s.readU64 (y + 80))
    (kinds : ∀ y, K y → Account y → readPubkey t (y + 40) = readPubkey s (y + 40) ∧ t.readU64 (y + 88) = s.readU64 (y + 88)) :
    Steady K s t := fun _ housed =>
  ⟨housed.moved e fun y m => lens y m (housed.accounts y m), keep, e, fun _ x m _ p =>
    have ⟨a, b⟩ := kinds x m (housed.accounts x m)
    p.words a (lens x m (housed.accounts x m)) b⟩

/-- Writes of the program itself into the data of the account at `p`, which put no mark of a lot or of an epoch record there. -/
theorem steady_data {K : UInt64 → Prop} {s t : SvmState} {p : UInt64} (kp : K p) (e : settingOf t = settingOf s)
    (far : ∀ a : UInt64, a.toNat < p.toNat + 88 ∨ p.toNat + 10328 ≤ a.toNat → t.mem a = s.mem a)
    (mark : t.readU64 (p + 88) = s.readU64 (p + 88) ∨ ¬ LockMark (t.readU64 (p + 88))) : Steady K s t := fun _ housed =>
  ⟨housed.data kp e far, fun y m _ a r => far a (by
    have r1 := r.1; have r2 := r.2
    rcases (housed.beside p y kp m).1 with q | q | q
    · subst q; omega
    · omega
    · omega), e, fun _ x m _ q => q.data (housed.accounts x m) (housed.beside p x kp m).1 far mark⟩

/-- A call made after writing only to new stack is stable, and keeps the addresses. -/
theorem stable_uses {K : UInt64 → Prop} {c : Calls} {k : Nat} {s u : SvmState} {i : CpiInvocation} (h : c u.mem i) (us : Uses k s u)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) : Stable K s c u.mem i :=
  ⟨h, fun _ _ _ acc a r => us.mem a (by have := acc.1; have := r.1; omega)⟩

theorem steady_call {K : UInt64 → Prop} {ix infos n seeds q rc : UInt64} {k : Nat} {s u t : SvmState} (us : Uses k s u)
    (e : settingOf u = settingOf s) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
        (run : sysInvokeSignedC ix infos n seeds q u = .ok rc t)
    (listing : Listing K (callOf u ix infos n seeds q)) : Steady K s t := fun room housed =>
  have there := housed.low e fun a l => us.mem a (by omega)
  ⟨call_housed run listing (fun _ m => m) there, fun _ hy acc a r =>
    (call_address run listing ⟨room, there⟩ hy acc r).trans (us.mem a (by have := acc.1; have := r.1; omega)),
    (call_setting run).trans e, fun _ x m f p =>
      f.call housed (housed.accounts x m) e (fun a l => us.mem a (by omega)) run listing (fun _ k => k) p⟩

theorem steady_called {K : UInt64 → Prop} {o : Order} {size : Nat} {s t : SvmState} (c : Called o size s t)
    (e : settingOf t = settingOf s)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (sub : ∀ a ∈ o.accounts, K a.1) : Steady K s t := by
  obtain ⟨u, ix, infos, n, seeds, q, us, -, listing, run⟩ := c
  refine steady_call us ((call_setting run).symm.trans e) top run (listing.mono fun y m => ?_)
  obtain ⟨a, m1, rfl⟩ := List.mem_map.mp m
  exact sub a m1

/-- A call that was stable seen from a later state is stable seen from the earlier one. -/
theorem Stable.back {K : UInt64 → Prop} {s u : SvmState} {c : Calls} (st : Steady K s u) {m : UInt64 → UInt8} {i : CpiInvocation}
    (h : Stable K u c m i) : Stable K s c m i := by
  refine ⟨h.1, fun kept y hy acc a r => ?_⟩
  obtain ⟨e, same⟩ := st.fenced kept
  exact (h.2 e y hy acc a r).trans (same y hy acc a r)

theorem Makes.rebase {α γ : Type} {f g : γ → Calls} (w : ∀ c m i, f c m i → g c m i) {l : List γ} {x : SolanaM α} {s : SvmState}
    (h : Makes (l.map f) x s) : Makes (l.map g) x s := by
  generalize e : l.map f = k at h
  induction h generalizing l with
  | quiet h => cases l with
    | nil => exact .quiet h
    | cons => cases e
  | next q _ ih => exact .next q fun x t r => ih x t r e
  | call a z _ ih =>
    cases l with
    | nil => cases e
    | cons c r =>
      injection e with first rest
      subst first
      exact .call (w _ _ _ a) z fun rc t q n => ih rc t q n rest

/-- The calls of `l`, each seen as stable from an earlier state. -/
theorem Makes.back {α : Type} {K : UInt64 → Prop} {s u : SvmState} {l : List Calls} {f : SolanaM α} {v : SvmState}
    (h : Makes (l.map (Stable K u)) f v) (st : Steady K s u) : Makes (l.map (Stable K s)) f v :=
  Makes.rebase (fun _ _ _ p => Stable.back st p) h

/-! ### The accounts of an instruction -/

/-- The call `c`, and at the moment it is made every account of `K` still has the address it had in `s`. -/
def Kept (K : UInt64 → Prop) (s : SvmState) (c : Calls) : Calls := fun m i =>
  c m i ∧ ∀ y, K y → Account y → ∀ a, AddressOf y a → m a = s.mem a

/-- The key of the account in slot `x` is none of the keys of the accounts in the slots `js`. -/
def KeyApart (s : SvmState) (arr x : UInt64) (js : List UInt64) : Prop :=
  ∀ j ∈ js, readPubkey s (s.readU64 (arr + 8 * x) + 8) ≠ readPubkey s (s.readU64 (arr + 8 * j) + 8)

theorem unwritten_slot {room : UInt64 → Nat} {s : SvmState} {arr x : UInt64} {n : Nat} {js : List UInt64} (inp : Input s arr n)
    (beside : Spaced room s arr n) (lens : Lengths room s arr n) (l : x.toNat < n) (small : ∀ j ∈ js, j.toNat < n)
        (keys : KeyApart s arr x js) :
    Unwritten (Slots s arr n) (At s arr js) s (s.readU64 (arr + 8 * x)) where
  fence := ⟨room, housed_slots inp beside lens⟩
  mine := ⟨x, l, rfl⟩
  accounts := by rintro _ ⟨i, li, rfl⟩; exact inp.acc i li
  listed := by rintro _ ⟨j, m, rfl⟩; exact ⟨j, small j m, rfl⟩
  other := by rintro _ ⟨j, m, rfl⟩; exact keys j m

end PerpUpG0004.CallRules
