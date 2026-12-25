/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What the proofs about the handlers share about their calls to other programs: which bytes of which accounts a call leaves
  alone, and how a statement about called programs that never write past the room of an account becomes one about a single
  accepted run. Which accounts a call may write is a parameter of every lemma (`W`).
-/
import PerpUpG0003.Orders
import PerpUpG0003.Payment
import PerpUpG0004.CallFrame

set_option autoImplicit false

namespace PerpUpG0004.CallRules

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment
open PerpUpG0004.CallFrame (Within within_guarded RunFits Fits Fitting Spaced call_outside call_accepted)

/-! ### What a call leaves alone

  Nothing is assumed about what a called program writes: a successful call changes bytes only inside the windows that the
  runtime gives it (`CallFrame.call_outside`). What stays is a premise about the size of these windows (`Fenced`) and one
  about the keys of the accounts (`Unwritten`). -/

/-- The bytes of the address of the account at `y`. -/
def AddressOf (y a : UInt64) : Prop := y.toNat + 8 ≤ a.toNat ∧ a.toNat < y.toNat + 40

/-- For some `room`, the accounts of `K` are one and the same or lie beside each other, and the called programs of `s` are
    `Within` it. The second part speaks of every call that could be made; the theorems about whole instructions ask it of
    their run only (`Roomy`). -/
def Fenced (K : UInt64 → Prop) (s : SvmState) : Prop :=
  ∃ room : UInt64 → Nat, (∀ y x, K y → K x → CallFrame.Beside room y x) ∧ Within room s

theorem Fenced.of {K : UInt64 → Prop} {s t : SvmState} (h : Fenced K s) (e : t.cpiHandler = s.cpiHandler) : Fenced K t := by
  obtain ⟨room, beside, within⟩ := h
  exact ⟨room, beside, within.of e⟩

/-- The account at `x` is one of `K`, the calls are `Fenced`, and the key of `x` is none of the keys of the accounts of `W`,
    which are those that the calls may write. The account may well be named by the calls as read only. -/
structure Unwritten (K W : UInt64 → Prop) (s : SvmState) (x : UInt64) : Prop where
  fence : Fenced K s
  mine : K x
  accounts : ∀ y, K y → Account y
  listed : ∀ y, W y → K y
  other : ∀ y, W y → readPubkey s (x + 8) ≠ readPubkey s (y + 8)

theorem Unwritten.account {K W : UInt64 → Prop} {s : SvmState} {x : UInt64} (h : Unwritten K W s x) : Account x := h.accounts x h.mine

/-- No other program changed the bytes `Inside` the account at `x`: its header without the lamports, and the first 4,104
    bytes of data. The called programs are the same. -/
structure Stays (x : UInt64) (s t : SvmState) : Prop where
  mem : ∀ a : UInt64, Inside x a → t.mem a = s.mem a
  handler : t.cpiHandler = s.cpiHandler

/-- From `s` to `t` every unwritten account keeps its bytes. -/
def Holds (K W : UInt64 → Prop) (s t : SvmState) : Prop :=
  ∀ x, Unwritten K W s x → Stays x s t ∧ Unwritten K W t x

theorem Holds.refl (K W : UInt64 → Prop) (s : SvmState) : Holds K W s s := fun _ h => ⟨⟨fun _ _ => rfl, rfl⟩, h⟩

theorem Holds.trans {K W : UInt64 → Prop} {s t u : SvmState} (a : Holds K W s t) (b : Holds K W t u) : Holds K W s u := fun x h =>
  let p := a x h
  let q := b x p.2
  ⟨⟨fun y r => (q.1.mem y r).trans (p.1.mem y r), q.1.handler.trans p.1.handler⟩, q.2⟩

theorem address_same {s t : SvmState} {y : UInt64} (acc : Account y) (same : ∀ a, AddressOf y a → t.mem a = s.mem a) :
    readPubkey t (y + 8) = readPubkey s (y + 8) := by
  have big := acc.2
  have e8 : (y + 8).toNat = y.toNat + 8 := plus (by simp; omega)
  exact key_same (by omega) fun a l r => same a ⟨by omega, by omega⟩

/-- The same called programs, and the same addresses of the accounts. -/
theorem Unwritten.moved {K W : UInt64 → Prop} {s t : SvmState} {x : UInt64} (h : Unwritten K W s x) (e : t.cpiHandler = s.cpiHandler)
    (same : ∀ y, K y → ∀ a, AddressOf y a → t.mem a = s.mem a) : Unwritten K W t x := by
  have key (y : UInt64) (m : K y) := address_same (h.accounts y m) (same y m)
  exact ⟨h.fence.of e, h.mine, h.accounts, h.listed, fun y m => by rw [key x h.mine, key y (h.listed y m)]; exact h.other y m⟩

/-- Steps that leave the accounts as they are. -/
theorem holds_low {K W : UInt64 → Prop} {s t : SvmState} (e : t.cpiHandler = s.cpiHandler)
    (mem : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → t.mem a = s.mem a) : Holds K W s t := fun x h => by
  have x1 := h.account.1
  exact ⟨⟨fun a ha => mem a (by have := ha.1; omega), e⟩,
    h.moved e fun y m a r => mem a (by have := (h.accounts y m).1; have := r.1; omega)⟩

theorem holds_uses {K W : UInt64 → Prop} {k : Nat} {s t : SvmState} (u : Uses k s t) (e : t.cpiHandler = s.cpiHandler)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) : Holds K W s t := holds_low e fun a l => u.mem a (by omega)

theorem holds_wrote {K W : UInt64 → Prop} {a n : Nat} {s t : SvmState} (w : Wrote a n s t) (e : t.cpiHandler = s.cpiHandler)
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
  obtain ⟨room, beside, within⟩ := fence
  have r1 := r.1; have r2 := r.2
  refine call_outside run (within _ _ (call_accepted run)) (by have := acc.1; omega) listing fun z _ mz _ => ?_
  obtain ⟨aside, ends⟩ := beside z y mz m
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
theorem holds_call {ix infos n seeds q rc : UInt64} {K W : UInt64 → Prop} {k : Nat} {s u t : SvmState} (us : Uses k s u) (e : u.cpiHandler = s.cpiHandler)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (run : sysInvokeSignedC ix infos n seeds q u = .ok rc t)
    (listing : Listing K (callOf u ix infos n seeds q)) (writes : Writes W u.mem (callOf u ix infos n seeds q)) : Holds K W s t := by
  refine (holds_uses us e top).trans fun x h => ?_
  have handled : t.cpiHandler = u.cpiHandler := call_handler run
  obtain ⟨room, beside, within⟩ := h.fence
  exact ⟨⟨call_frame run (within _ _ (call_accepted run)) listing writes h.account (fun y m => beside y x m h.mine) fun _ => h.other, handled⟩,
    h.moved handled fun y m a r => call_address run listing h.fence m (h.accounts y m) r⟩

/-- From `s` to `t`: if the called programs of `s` are `Within` some `room`, every account beside those of `K` keeps the bytes
    `Inside` it. For one of `K` this needs that its key is none of the keys of the accounts of `W`. -/
def Frames (K W : UInt64 → Prop) (s t : SvmState) : Prop :=
  ∀ (room : UInt64 → Nat) (x : UInt64), Within room s → Account x → (∀ y, K y → CallFrame.Beside room y x) →
    (K x → ∀ y, W y → readPubkey s (x + 8) ≠ readPubkey s (y + 8)) → CallFrame.Same x s t

/-- `call_frame` for a call made after writing only to new stack. -/
theorem frames_call {ix infos n seeds q rc : UInt64} {K W : UInt64 → Prop} {k : Nat} {s u t : SvmState} (us : Uses k s u) (e : u.cpiHandler = s.cpiHandler)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (run : sysInvokeSignedC ix infos n seeds q u = .ok rc t)
    (listing : Listing K (callOf u ix infos n seeds q)) (writes : Writes W u.mem (callOf u ix infos n seeds q))
    (accounts : ∀ y, W y → Account y) : Frames K W s t := by
  intro room x within ax beside other
  have key (y : UInt64) (ay : Account y) : readPubkey u (y + 8) = readPubkey s (y + 8) :=
    address_same ay fun a r => us.mem a (by have := ay.1; have := r.1; omega)
  have low : CallFrame.Same x s u := fun a h => us.mem a (by have := ax.1; have := h.1; omega)
  exact low.trans (call_frame run (within.of e _ _ (call_accepted run)) listing writes ax beside fun m y w => by
    rw [key x ax, key y (accounts y w)]; exact other m y w)

/-- What an order that went out says about the unwritten accounts. -/
theorem holds_called {o : Order} {K W : UInt64 → Prop} {size : Nat} {s t : SvmState} (c : Called o size s t) (e : t.cpiHandler = s.cpiHandler)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (sub : ∀ a ∈ o.accounts, K a.1) (writes : ∀ a ∈ o.accounts, a.2.1 ≠ 0 → W a.1) : Holds K W s t := by
  obtain ⟨u, ix, infos, n, seeds, q, us, placed, listing, run⟩ := c
  refine holds_call us ((call_handler run).symm.trans e) top run (listing.mono fun y m => ?_) (placed_writes placed writes)
  obtain ⟨a, m1, rfl⟩ := List.mem_map.mp m
  exact sub a m1

/-! ### The accounts of an instruction keep their addresses between the calls -/

/-- The accounts in the first `n` slots of the instruction. -/
def Slots (s : SvmState) (arr : UInt64) (n : Nat) (y : UInt64) : Prop := ∃ i : UInt64, i.toNat < n ∧ y = s.readU64 (arr + 8 * i)

/-- The accounts of the instruction at the positions `js`. -/
def At (s : SvmState) (arr : UInt64) (js : List UInt64) (y : UInt64) : Prop := ∃ j ∈ js, y = s.readU64 (arr + 8 * j)

/-- The call `c`, and at the moment it is made every account of `K` still has the address it had in `s`, if the called
    programs are `Fenced`. -/
def Stable (K : UInt64 → Prop) (s : SvmState) (c : Calls) : Calls := fun m i =>
  c m i ∧ (Fenced K s → ∀ y, K y → Account y → ∀ a, AddressOf y a → m a = s.mem a)

/-- Between `s` and `t` no account of `K` changed its address, if the called programs are `Fenced`. -/
def Steady (K : UInt64 → Prop) (s t : SvmState) : Prop :=
  Fenced K s → t.cpiHandler = s.cpiHandler ∧ ∀ y, K y → Account y → ∀ a, AddressOf y a → t.mem a = s.mem a

theorem Steady.refl (K : UInt64 → Prop) (s : SvmState) : Steady K s s := fun _ => ⟨rfl, fun _ _ _ _ _ => rfl⟩

theorem Steady.trans {K : UInt64 → Prop} {s t u : SvmState} (a : Steady K s t) (b : Steady K t u) : Steady K s u := fun k => by
  obtain ⟨h1, m1⟩ := a k
  obtain ⟨h2, m2⟩ := b (k.of h1)
  exact ⟨h2.trans h1, fun y hy acc a r => (m2 y hy acc a r).trans (m1 y hy acc a r)⟩

/-- Steps that leave the accounts as they are. -/
theorem steady_low {K : UInt64 → Prop} {s t : SvmState} (e : t.cpiHandler = s.cpiHandler)
    (mem : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → t.mem a = s.mem a) : Steady K s t := fun _ =>
  ⟨e, fun _ _ acc a r => mem a (by have := acc.1; have := r.1; omega)⟩

theorem steady_uses {K : UInt64 → Prop} {k : Nat} {s t : SvmState} (u : Uses k s t) (e : t.cpiHandler = s.cpiHandler)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) : Steady K s t := steady_low e fun a l => u.mem a (by omega)

theorem steady_ran {K : UInt64 → Prop} {s t : SvmState} (e : t.cpiHandler = s.cpiHandler)
    (keep : ∀ y, K y → Account y → ∀ a, AddressOf y a → t.mem a = s.mem a) : Steady K s t := fun _ => ⟨e, keep⟩

/-- A call made after writing only to new stack is stable, and keeps the addresses. -/
theorem stable_uses {K : UInt64 → Prop} {c : Calls} {k : Nat} {s u : SvmState} {i : CpiInvocation} (h : c u.mem i) (us : Uses k s u)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) : Stable K s c u.mem i :=
  ⟨h, fun _ _ _ acc a r => us.mem a (by have := acc.1; have := r.1; omega)⟩

theorem steady_call {K : UInt64 → Prop} {ix infos n seeds q rc : UInt64} {k : Nat} {s u t : SvmState} (us : Uses k s u)
    (e : u.cpiHandler = s.cpiHandler) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (run : sysInvokeSignedC ix infos n seeds q u = .ok rc t)
    (listing : Listing K (callOf u ix infos n seeds q)) : Steady K s t := fun fence =>
  ⟨(call_handler run).trans e, fun _ hy acc a r =>
    (call_address run listing (fence.of e) hy acc r).trans (us.mem a (by have := acc.1; have := r.1; omega))⟩

theorem steady_called {K : UInt64 → Prop} {o : Order} {size : Nat} {s t : SvmState} (c : Called o size s t) (e : t.cpiHandler = s.cpiHandler)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (sub : ∀ a ∈ o.accounts, K a.1) : Steady K s t := by
  obtain ⟨u, ix, infos, n, seeds, q, us, -, listing, run⟩ := c
  refine steady_call us ((call_handler run).symm.trans e) top run (listing.mono fun y m => ?_)
  obtain ⟨a, m1, rfl⟩ := List.mem_map.mp m
  exact sub a m1

/-- A call that was stable seen from a later state is stable seen from the earlier one. -/
theorem Stable.back {K : UInt64 → Prop} {s u : SvmState} {c : Calls} (st : Steady K s u) {m : UInt64 → UInt8} {i : CpiInvocation}
    (h : Stable K u c m i) : Stable K s c m i := by
  refine ⟨h.1, fun kept y hy acc a r => ?_⟩
  obtain ⟨e, same⟩ := st kept
  exact (h.2 (kept.of e) y hy acc a r).trans (same y hy acc a r)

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
/-! ### The instructions, with premises about their own run

  The lemmas above assume of every call that could be made that it is `Within` the room of the accounts. Here this is
  asked of the calls of the run only (`RunFits`): the run is replayed with called programs that refuse what does not fit. -/

theorem quiet_other {α : Type} {f : SolanaM α} {Q : Calls} {u : SvmState} (q : Quiet f (guarded Q u)) : Quiet f u := by
  have back : f u = outcome (fun t => { t with cpiHandler := u.cpiHandler }) (f (guarded Q u)) := q.1 u.cpiHandler
  refine ⟨fun h => ?_, fun a t e => ?_⟩
  · have there : f { u with cpiHandler := h } = outcome (fun t => { t with cpiHandler := h }) (f (guarded Q u)) := q.1 h
    rw [there, back]
    cases f (guarded Q u) <;> rfl
  · rw [e] at back
    cases r : f (guarded Q u) with
    | ok b v =>
      rw [r] at back
      simp only [outcome, SvmStep.ok.injEq] at back
      rw [back.2]
      exact q.2 b v r
    | err b v => rw [r] at back; cases back

/-- If a run begins with a call, succeeds and `RunFits`, the called program accepted that first call and the call fits. -/
theorem call_fits {α : Type} {room : UInt64 → Nat} {ix infos n seeds k : UInt64} {f : UInt64 → SolanaM α} {u v : SvmState} {a : α}
    (fits : RunFits room (sysInvokeSignedC ix infos n seeds k >>= f) u) (run : (sysInvokeSignedC ix infos n seeds k >>= f) u = .ok a v) :
    Fitting room u u.mem (callOf u ix infos n seeds k) := by
  obtain ⟨rc, t, e, -⟩ := bind_ok.mp (fits.run run)
  have yes := call_accepted e
  refine Classical.byContradiction fun q => ?_
  · have no : ((guarded (Fitting room u) u).cpiHandler (guarded (Fitting room u) u).mem
        (callOf (guarded (Fitting room u) u) ix infos n seeds k)).1 = 1 := by
      exact congrArg Prod.fst (ite_eq_right q)
    rw [no] at yes
    cases yes

/-- What follows a successful first step of a run that `RunFits` does so too, if the step makes only calls that fit (`Only`) and
    leaves the called programs as they are. -/
theorem fits_after {α β : Type} {room : UInt64 → Nat} {m : SolanaM β} {f : β → SolanaM α} {u t : SvmState} {x : β}
    (fits : RunFits room (m >>= f) u) (first : Only (Fitting room u) m u) (e : m u = .ok x t) (same : t.cpiHandler = u.cpiHandler) :
    RunFits room (f x) t := by
  have g : m (guarded (Fitting room u) u) = .ok x (guarded (Fitting room u) t) := by
    rw [show m (guarded (Fitting room u) u) = _ from first, e]; rfl
  have whole : (m >>= f) (guarded (Fitting room u) u) = outcome (guarded (Fitting room u)) ((m >>= f) u) := fits
  rw [bind_err g, bind_err e] at whole
  have q : Fitting room t = Fitting room u := by unfold Fitting; rw [same]
  unfold RunFits Only
  rw [q]
  exact whole

/-- A successful run that `RunFits` makes the calls that it makes when the called programs also refuse what does not fit. -/
theorem makes_other {α : Type} {room : UInt64 → Nat} {l : List Calls} {f : SolanaM α} {g : SvmState} (h : Makes l f g) :
    ∀ (u : SvmState), g = guarded (Fitting room u) u → RunFits room f u → ∀ (a : α) (v : SvmState), f u = .ok a v → Makes l f u := by
  induction h with
  | quiet q => intro u e _ _ _ _; subst e; exact .quiet (quiet_other q)
  | next q _ ih =>
    intro u e fits a v run
    subst e
    have qu := quiet_other q
    refine .next qu fun x t e1 => ?_
    have same := qu.handler e1
    have first := qu.only (Fitting room u)
    have there : _ = _ := first
    rw [e1] at there
    have rest : _ = _ := run
    rw [bind_err e1] at rest
    exact ih x _ there t (by unfold Fitting; rw [same]) (fits_after fits first e1 same) a v rest
  | call c z _ ih =>
    intro u e fits a v run
    subst e
    have first := only_call (call_fits fits run)
    refine .call c (fun rc t e1 n => ?_) fun rc t e1 n => ?_
    · have there : _ = _ := first
      rw [e1] at there
      obtain ⟨-, x, w, bad⟩ := z rc _ there n
      have rest : _ = _ := fits.run run
      rw [bind_err there, bad] at rest
      cases rest
    · have there : _ = _ := first
      rw [e1] at there
      have same := call_handler e1
      have rest : _ = _ := run
      rw [bind_err e1] at rest
      exact ih rc _ there n t (by unfold Fitting; rw [same]) (fits_after fits first e1 same) a v rest

/-- `f` succeeds from `s`, and for some `room` the accounts of `K` lie `Beside` each other and the run `RunFits`. -/
def Roomy {α : Type} (K : UInt64 → Prop) (f : SolanaM α) (s : SvmState) : Prop :=
  ∃ room : UInt64 → Nat, (∀ y x, K y → K x → CallFrame.Beside room y x) ∧ RunFits room f s ∧ ∃ a t, f s = .ok a t

/-- The call `c`, and at the moment it is made every account of `K` still has the address it had in `s`. -/
def Kept (K : UInt64 → Prop) (s : SvmState) (c : Calls) : Calls := fun m i =>
  c m i ∧ ∀ y, K y → Account y → ∀ a, AddressOf y a → m a = s.mem a

/-- The call `c`, and if the run of `f` from `s` that makes it is `Roomy`, the call is `Kept`. Of a run that fails only `c` is said; the runtime takes its calls back. -/
def Settled {α : Type} (K : UInt64 → Prop) (f : SolanaM α) (s : SvmState) (c : Calls) : Calls := fun m i =>
  c m i ∧ (Roomy K f s → Kept K s c m i)

theorem makes_settled {α : Type} {K : UInt64 → Prop} {l : List Calls} {f : SolanaM α} {s : SvmState}
    (all : ∀ Q : Calls, Makes (l.map (Stable K (guarded Q s))) f (guarded Q s)) (plain : Makes (l.map (Stable K s)) f s) :
    Makes (l.map (Settled K f s)) f s := by
  by_cases roomy : Roomy K f s
  · obtain ⟨room, beside, fits, a, t, run⟩ := roomy
    have fence : Fenced K (guarded (Fitting room s) s) := ⟨room, beside, within_guarded room s⟩
    exact makes_other (Makes.rebase (fun _ _ _ p => ⟨p.1, fun _ => ⟨p.1, p.2 fence⟩⟩) (all (Fitting room s))) s rfl fits a t run
  · exact Makes.rebase (fun _ _ _ p => ⟨p.1, fun r => absurd r roomy⟩) plain

theorem slots_beside {room : UInt64 → Nat} {s : SvmState} {arr : UInt64} {n : Nat} (h : Spaced room s arr n) :
    ∀ y x, Slots s arr n y → Slots s arr n x → CallFrame.Beside room y x := by
  rintro _ _ ⟨i, li, rfl⟩ ⟨j, lj, rfl⟩
  exact h i j li lj

/-- The key of the account in slot `x` is none of the keys of the accounts in the slots `js`. -/
def KeyApart (s : SvmState) (arr x : UInt64) (js : List UInt64) : Prop :=
  ∀ j ∈ js, readPubkey s (s.readU64 (arr + 8 * x) + 8) ≠ readPubkey s (s.readU64 (arr + 8 * j) + 8)

theorem unwritten_slot {room : UInt64 → Nat} {s : SvmState} {arr x : UInt64} {n : Nat} {js : List UInt64} (inp : Input s arr n)
    (beside : Spaced room s arr n) (l : x.toNat < n) (small : ∀ j ∈ js, j.toNat < n) (keys : KeyApart s arr x js) :
    Unwritten (Slots s arr n) (At s arr js) (guarded (Fitting room s) s) (s.readU64 (arr + 8 * x)) where
  fence := ⟨room, slots_beside beside, within_guarded room s⟩
  mine := ⟨x, l, rfl⟩
  accounts := by rintro _ ⟨i, li, rfl⟩; exact inp.acc i li
  listed := by rintro _ ⟨j, m, rfl⟩; exact ⟨j, small j m, rfl⟩
  other := by rintro _ ⟨j, m, rfl⟩; exact keys j m

theorem input_guard {s : SvmState} {arr : UInt64} {n : Nat} (h : Input s arr n) (Q : Calls) : Input (guarded Q s) arr n :=
  ⟨h.low, h.high, h.acc, h.apart⟩

end PerpUpG0004.CallRules
