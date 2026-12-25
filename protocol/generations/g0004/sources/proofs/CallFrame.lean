/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What a call of one of the two programs leaves as it was, whatever the called program does.

  Two rules of the runtime are assumed about called programs: `Unlisted`, a call changes no byte `Inside` an account that
  it was not given, and `ReadOnly`, nor of one that it names as writable nowhere. Both are proved for the runtime's
  built-in programs and are hypotheses elsewhere, never axioms.
-/
import PerpUpG0003.Steps
import PerpUpG0003.Orders
import PerpUpG0003.Payment

set_option autoImplicit false

namespace PerpUpG0004.CallFrame

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment

/-! ### The rule of the runtime -/

/-- ASSUMED RUNTIME RULE, proved below for the runtime's built-in programs (`unlisted_builtin`): in a passed call whose
    account infos all stand for accounts that are not `x` and lie apart from it, no byte `Inside` the account at `x`
    changes. -/
def Unlisted (s : SvmState) (x : UInt64) : Prop :=
  ∀ (m : SvmState) (inv : CpiInvocation), Passed m.mem inv (fun y => y ≠ x ∧ Aside y x) → ∀ a : UInt64, Inside x a →
    (s.cpiHandler m.mem inv).2 a = m.mem a

theorem unlisted_builtin {s : SvmState} (h : s.cpiHandler = defaultCpiHandler) {x : UInt64} (x1 : ACC_MEM_LO.toNat ≤ x.toNat)
    (x2 : x.toNat < 2 ^ 62) : Unlisted s x := by
  intro m inv q a ha
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have a1 := ha.1; have a2 := ha.2.1
  rw [h]
  refine q.builtin (by omega) fun y _ y2 aside i _ _ _ => ?_
  obtain ⟨ne, aside⟩ := aside
  rcases aside with rfl | c | c
  · exact absurd rfl ne
  · exact ⟨by omega, fun _ => by omega⟩
  · exact ⟨by omega, fun _ => by omega⟩

theorem Unlisted.of {s t : SvmState} {x : UInt64} (h : Unlisted s x) (e : t.cpiHandler = s.cpiHandler) : Unlisted t x := by
  intro m inv; rw [e]; exact h m inv

/-- ASSUMED RUNTIME RULE, proved below for the runtime's built-in programs (`read_only_builtin`): in a passed call whose
    account infos stand for the account at `x` or for accounts apart from it, and which names the key of `x` as writable
    nowhere, no byte `Inside` the account at `x` changes. -/
def ReadOnly (s : SvmState) (x : UInt64) : Prop :=
  ∀ (m : SvmState) (inv : CpiInvocation), Passed m.mem inv (fun y => Aside y x) →
    (∀ w ∈ decodeCpiMetas m.mem inv.metasPtr inv.metasLen.toNat, w.isWritable = true → memEq32 m.mem (x + 8) w.pubkeyPtr = false) →
      ∀ a : UInt64, Inside x a → (s.cpiHandler m.mem inv).2 a = m.mem a

theorem read_only_builtin {s : SvmState} (h : s.cpiHandler = defaultCpiHandler) {x : UInt64} (x1 : ACC_MEM_LO.toNat ≤ x.toNat)
    (x2 : x.toNat < 2 ^ 62) : ReadOnly s x := by
  intro m inv q quiet a ha
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have a1 := ha.1; have a2 := ha.2.1
  rw [h]
  refine q.builtin (by omega) fun y _ y2 aside i active place named => ?_
  rcases aside with rfl | c | c
  · exfalso
    have key := (q.target active named).key
    have l : i.lamportsPtr.toNat = y.toNat + 72 := by rw [place]; exact plus (by simp; omega)
    have e : i.keyPtr = y + 8 := UInt64.toNat_inj.mp (by rw [plus (by simp; omega)]; simp; omega)
    obtain ⟨w, mine, writable, same⟩ := named
    rw [e, quiet w mine writable] at same
    cases same
  · exact ⟨by omega, fun _ => by omega⟩
  · exact ⟨by omega, fun _ => by omega⟩

theorem ReadOnly.of {s t : SvmState} {x : UInt64} (h : ReadOnly s x) (e : t.cpiHandler = s.cpiHandler) : ReadOnly t x := by
  intro m inv; rw [e]; exact h m inv

/-! ### What a stretch of the program leaves as it was -/

/-- From `s` to `t`, with calls that are given accounts of `K` only: the stack in use keeps its bytes, at most `k` more
    bytes of stack are taken, the called programs are the same, every account apart from all of `K` keeps its record,
    under `Unlisted`, and every account that is one of `K` or apart from them keeps its key, under `AddressesKept`. -/
structure Frame (K : UInt64 → Prop) (k : Nat) (s t : SvmState) : Prop where
  stack : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat < ACC_MEM_LO.toNat → t.mem a = s.mem a
  low : t.stackSp.toNat ≤ s.stackSp.toNat
  room : s.stackSp.toNat ≤ t.stackSp.toNat + k
  handler : t.cpiHandler = s.cpiHandler
  keeps : ∀ x : UInt64, Account x → (∀ y, K y → y ≠ x ∧ Aside y x) → Unlisted s x → ∀ a : UInt64, Inside x a → t.mem a = s.mem a
  keys : ∀ x : UInt64, Account x → (∀ y, K y → Aside y x) → AddressesKept s (fun y => y = x) →
    ∀ a : UInt64, x.toNat + 8 ≤ a.toNat → a.toNat < x.toNat + 40 → t.mem a = s.mem a

theorem Frame.refl (K : UInt64 → Prop) (s : SvmState) : Frame K 0 s s :=
  ⟨fun _ _ _ => rfl, Nat.le_refl _, Nat.le_refl _, rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩

theorem Frame.trans {K : UInt64 → Prop} {j k : Nat} {s t u : SvmState} (a : Frame K j s t) (b : Frame K k t u) : Frame K (j + k) s u :=
  ⟨fun x h l => (b.stack x (Nat.le_trans a.low h) l).trans (a.stack x h l), Nat.le_trans b.low a.low,
    by have := a.room; have := b.room; omega,
    b.handler.trans a.handler, fun x ax k r y hy => (b.keeps x ax k (r.of a.handler) y hy).trans (a.keeps x ax k r y hy),
    fun x ax k r y l h => (b.keys x ax k (r.of a.handler) y l h).trans (a.keys x ax k r y l h)⟩

theorem Frame.more {K : UInt64 → Prop} {j k : Nat} {s t : SvmState} (a : Frame K j s t) (h : j ≤ k) : Frame K k s t :=
  ⟨a.stack, a.low, Nat.le_trans a.room (by omega), a.handler, a.keeps, a.keys⟩

theorem Frame.mono {K L : UInt64 → Prop} {k : Nat} {s t : SvmState} (a : Frame K k s t) (h : ∀ y, K y → L y) : Frame L k s t :=
  ⟨a.stack, a.low, a.room, a.handler, fun x ax n => a.keeps x ax fun y m => n y (h y m),
    fun x ax n => a.keys x ax fun y m => n y (h y m)⟩

/-- Steps that write to new stack only and call nobody. -/
theorem Frame.of_uses {K : UInt64 → Prop} {k : Nat} {s t : SvmState} (u : Uses k s t) (e : t.cpiHandler = s.cpiHandler)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) : Frame K k s t :=
  ⟨fun a h _ => u.mem a h, u.low, u.room, e, fun x ax _ _ a ha => u.mem a (by have := ax.1; have := ha.1; omega),
    fun x ax _ _ a l _ => u.mem a (by have := ax.1; omega)⟩

/-- A word on the stack that was in use. -/
theorem Frame.word {K : UInt64 → Prop} {k : Nat} {s t : SvmState} (f : Frame K k s t) {p : UInt64} (h : s.stackSp.toNat ≤ p.toNat)
    (l : p.toNat + 8 ≤ ACC_MEM_LO.toNat) : t.readU64 p = s.readU64 p := by
  have : ACC_MEM_LO.toNat = 0x400000000 := rfl
  exact read64_same (by omega) (fun x a b => f.stack x (Nat.le_trans h a) (by omega))

/-- The record of the account at `x` is in `t` as it was in `s`. -/
def Same (x : UInt64) (s t : SvmState) : Prop := ∀ a : UInt64, Inside x a → t.mem a = s.mem a

theorem Same.refl (x : UInt64) (s : SvmState) : Same x s s := fun _ _ => rfl
theorem Same.trans {x : UInt64} {s t u : SvmState} (a : Same x s t) (b : Same x t u) : Same x s u :=
  fun y h => (b y h).trans (a y h)

/-- A word of the data of an account that is as it was. -/
theorem Same.word {x o : UInt64} {s t : SvmState} (h : Same x s t) (a : Account x) (l : o.toNat ≤ 4096) :
    t.readU64 (x + 88 + o) = s.readU64 (x + 88 + o) := by
  have big := a.2
  have e1 : (x + 88).toNat = x.toNat + 88 := plus (by simp; omega)
  have e : (x + 88 + o).toNat = x.toNat + 88 + o.toNat := by rw [plus (by omega), e1]
  exact read64_same (by omega) fun b y z => h b ⟨by omega, by omega, by omega⟩

/-- A key in the header of an account that is as it was. -/
theorem Same.key {x o : UInt64} {s t : SvmState} (h : Same x s t) (a : Account x) (l : o.toNat + 32 ≤ 72) :
    readPubkey t (x + o) = readPubkey s (x + o) := by
  have big := a.2
  have e : (x + o).toNat = x.toNat + o.toNat := plus (by omega)
  exact key_same (by omega) fun b y z => h b ⟨by omega, by omega, by omega⟩

/-! ### One call -/

/-- **A call that goes out of a block on the stack is framed by the accounts laid into the block.** `f` are those accounts,
    `w` what was written into the rest of the block afterwards. What the instruction says does not matter. -/
theorem send_frame {K : UInt64 → Prop} {s s0 s1 u t : SvmState} {b i cnt seeds q : UInt64} {n size : Nat} {l : List Seat}
    {v : Unit} (us : Uses size s s0) (e : b.toNat + size = s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (f : Filled s0 s1 b i n l)
    (w : Touched (fun x => b.toNat ≤ x ∧ x < b.toNat + 40 ∨ b.toNat + n ≤ x ∧ x < b.toNat + size) s1 u)
    (same : u.cpiHandler = s.cpiHandler)
    (hn : cnt.toNat = l.length) (c : 40 + 16 * l.length ≤ i.toNat ∧ i.toNat + 56 * l.length ≤ n ∧ n ≤ size)
    (run : (sysInvokeSignedC b (b + i) cnt seeds q >>= fun rc => SolanaM.require (rc == 0) rc) u = .ok v t)
    (high : ∀ a ∈ l, K a.1 ∧ Account a.1) : Frame K size s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  obtain ⟨c1, c2, c3⟩ := c
  have b40 : (b + 40).toNat = b.toNat + 40 := plus (n := 40) (by simp; omega)
  have bi : (b + i).toNat = b.toNat + i.toNat := plus (by omega)
  have all := f.only.trans w
  have use : Uses size s u := ⟨fun x k => (all.mem x (by omega)).trans (us.mem x k), by rw [all.sp]; exact us.low,
    by rw [all.sp]; exact us.room, all.calls.trans us.calls⟩
  have rows : Rows u (b + 40) (b + i) l := rows_keep w l f.rows (by omega) (by omega) (fun x h => by omega) (fun x h => by omega)
  obtain ⟨rc, t', call, z0⟩ := bind_ok.mp run
  obtain ⟨z, rfl⟩ := require_ok.mp z0
  have listing := rows_listing (q := q) (seeds := seeds) rows hn (by have := us.low; omega) fun a m => (high a m).2
  have handled : t.cpiHandler = s.cpiHandler := (call_handler call).trans same
  refine ⟨fun x h k => (call_keeps call k fun info m => ?_).trans (use.mem x h), ?_, ?_, handled, fun x ax apart rule a ha => ?_,
    fun x ax aside rule a l h => ?_⟩
  · change info ∈ decodeCpiInfos u.mem (b + i) cnt.toNat at m
    rw [hn] at m
    obtain ⟨a, m1, m2, m3, m4⟩ := rows_infos _ rows (by omega) info m
    have up := (high a m1).2
    have u1 := up.1; have u2 := up.2
    have e72 : (a.1 + 72).toNat = a.1.toNat + 72 := plus (by simp; omega)
    rw [m2]
    have := us.low
    omega
  · rw [(call_recorded call (eq_of_beq z)).2]; exact use.low
  · rw [(call_recorded call (eq_of_beq z)).2]; exact use.room
  · have passed : Passed u.mem (callOf u b (b + i) cnt seeds q) (fun y => y ≠ x ∧ Aside y x) :=
      passed_run call listing fun y m => by
        obtain ⟨p, m1, rfl⟩ := List.mem_map.mp m
        exact apart _ (high p m1).1
    exact (call_same call (rule.of same u _ passed a ha)).trans (use.mem a (by have := ax.1; have := ha.1; omega))
  · have passed : Passed u.mem (callOf u b (b + i) cnt seeds q) (fun y => Aside y x) :=
      passed_run call listing fun y m => by
        obtain ⟨p, m1, rfl⟩ := List.mem_map.mp m
        exact aside _ (high p m1).1
    exact (call_same call ((rule.of same) u.mem _ x rfl ax.1 ax.2 passed a l h)).trans (use.mem a (by have := ax.1; omega))

/-- From `s` to `t`, through a call to the program whose id lies at `P`, given accounts of `K` only: an account apart
    from all of `K` or one of them, which another program than the called one owns, keeps its record, if the runtime keeps
    it (`Shields`). -/
def Kept (P : UInt64) (K : UInt64 → Prop) (s t : SvmState) : Prop :=
  ∀ (key : Pubkey) (x : UInt64), Account x → (∀ y, K y → Aside y x) → Shields s key x → readPubkey s (x + 40) = key →
    readPubkey s P ≠ key → Same x s t

/-- The same call as `send_frame`, for the owned accounts: what `Shields` keeps. -/
theorem send_keeps {K : UInt64 → Prop} {s s0 s1 u t : SvmState} {b i cnt seeds q P : UInt64} {n size : Nat} {l : List Seat}
    {v : Unit} (us : Uses size s s0) (e : b.toNat + size = s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (f : Filled s0 s1 b i n l)
    (w : Touched (fun x => b.toNat ≤ x ∧ x < b.toNat + 40 ∨ b.toNat + n ≤ x ∧ x < b.toNat + size) s1 u)
    (same : u.cpiHandler = s.cpiHandler)
    (hn : cnt.toNat = l.length) (c : 40 + 16 * l.length ≤ i.toNat ∧ i.toNat + 56 * l.length ≤ n ∧ n ≤ size)
    (run : (sysInvokeSignedC b (b + i) cnt seeds q >>= fun rc => SolanaM.require (rc == 0) rc) u = .ok v t)
    (high : ∀ a ∈ l, K a.1 ∧ Account a.1) (prog : u.readU64 b = P) (account : ACC_MEM_LO.toNat ≤ P.toNat)
    (bound : P.toNat + 32 ≤ 2 ^ 64) : Kept P K s t := by
  intro key x ax aside shield own other a ha
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  obtain ⟨c1, c2, c3⟩ := c
  have b40 : (b + 40).toNat = b.toNat + 40 := plus (n := 40) (by simp; omega)
  have bi : (b + i).toNat = b.toNat + i.toNat := plus (by omega)
  have all := f.only.trans w
  have use : Uses size s u := ⟨fun x k => (all.mem x (by omega)).trans (us.mem x k), by rw [all.sp]; exact us.low,
    by rw [all.sp]; exact us.room, all.calls.trans us.calls⟩
  have rows : Rows u (b + 40) (b + i) l := rows_keep w l f.rows (by omega) (by omega) (fun x h => by omega) (fun x h => by omega)
  obtain ⟨rc, t', call, z0⟩ := bind_ok.mp run
  obtain ⟨-, rfl⟩ := require_ok.mp z0
  have listing := rows_listing (q := q) (seeds := seeds) rows hn (by have := us.low; omega) fun a m => (high a m).2
  have passed : Passed u.mem (callOf u b (b + i) cnt seeds q) (fun y => Aside y x) :=
    passed_run call listing fun y m => by
      obtain ⟨p, m1, rfl⟩ := List.mem_map.mp m
      exact aside _ (high p m1).1
  have big := ax.2
  have x40 : (x + 40).toNat = x.toNat + 40 := plus (by simp; omega)
  have own' : readPubkey u (x + 40) = key := by
    rw [key_same (s := s) (t := u) (p := x + 40) (by omega) fun y l1 _ => use.mem y (by have := ax.1; omega)]
    exact own
  have called : (callOf u b (b + i) cnt seeds q).progKeyPtr = P := prog
  have other' : readPubkey u (callOf u b (b + i) cnt seeds q).progKeyPtr ≠ key := by
    rw [called, key_same (s := s) (t := u) (p := P) bound fun y l1 _ => use.mem y (by omega)]
    exact other
  have kept := shield u _ passed own' other' a ha
  rw [← same] at kept
  exact (call_same call kept).trans (use.mem a (by have := ax.1; have := ha.1; omega))

/-- The same call as `send_frame`, for an account that the block lists as read only: what `ReadOnly` keeps. The head of the
    call names the list in the block, and the key of `x` is not that of a writable account. -/
theorem send_reads {s s0 s1 u t : SvmState} {b i cnt seeds q P d len x : UInt64} {n size : Nat} {l : List Seat}
    {v : Unit} (us : Uses size s s0) (e : b.toNat + size = s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (f : Filled s0 s1 b i n l)
    (w : Touched (fun x => b.toNat ≤ x ∧ x < b.toNat + 40 ∨ b.toNat + n ≤ x ∧ x < b.toNat + size) s1 u)
    (same : u.cpiHandler = s.cpiHandler)
    (hn : cnt.toNat = l.length) (c : 40 + 16 * l.length ≤ i.toNat ∧ i.toNat + 56 * l.length ≤ n ∧ n ≤ size)
    (run : (sysInvokeSignedC b (b + i) cnt seeds q >>= fun rc => SolanaM.require (rc == 0) rc) u = .ok v t)
    (head : Head u b P (b + 40) cnt d len) (ax : Account x) (high : ∀ a ∈ l, Aside a.1 x ∧ Account a.1) (rule : ReadOnly s x)
    (quiet : ∀ a ∈ l, a.2.1 ≠ 0 → readPubkey s (x + 8) ≠ readPubkey s (a.1 + 8)) : Same x s t := by
  intro a ha
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  obtain ⟨c1, c2, c3⟩ := c
  have b40 : (b + 40).toNat = b.toNat + 40 := plus (n := 40) (by simp; omega)
  have bi : (b + i).toNat = b.toNat + i.toNat := plus (by omega)
  have all := f.only.trans w
  have use : Uses size s u := ⟨fun x k => (all.mem x (by omega)).trans (us.mem x k), by rw [all.sp]; exact us.low,
    by rw [all.sp]; exact us.room, all.calls.trans us.calls⟩
  have rows : Rows u (b + 40) (b + i) l := rows_keep w l f.rows (by omega) (by omega) (fun x h => by omega) (fun x h => by omega)
  obtain ⟨rc, t', call, z0⟩ := bind_ok.mp run
  obtain ⟨-, rfl⟩ := require_ok.mp z0
  have listing := rows_listing (q := q) (seeds := seeds) rows hn (by have := us.low; omega) fun a m => (high a m).2
  have passed : Passed u.mem (callOf u b (b + i) cnt seeds q) (fun y => Aside y x) :=
    passed_run call listing fun y m => by
      obtain ⟨p, m1, rfl⟩ := List.mem_map.mp m
      exact (high p m1).1
  have key (y : UInt64) (ay : Account y) : readPubkey u (y + 8) = readPubkey s (y + 8) := by
    have y1 := ay.1; have y2 := ay.2
    have e8 : (y + 8).toNat = y.toNat + 8 := plus (by simp; omega)
    exact use.key (by omega) (by omega)
  refine (call_same call ((rule.of same) u _ passed (fun w m writable => ?_) a ha)).trans (use.mem a (by have := ax.1; have := ha.1; omega))
  have metas : decodeCpiMetas u.mem (callOf u b (b + i) cnt seeds q).metasPtr (callOf u b (b + i) cnt seeds q).metasLen.toNat = l.map seen := by
    have e1 : (callOf u b (b + i) cnt seeds q).metasPtr = b + 40 := head.2.1
    have e2 : (callOf u b (b + i) cnt seeds q).metasLen = cnt := head.2.2.1
    rw [e1, e2, hn]
    exact rows_metas _ rows
  rw [metas] at m
  obtain ⟨p, m1, rfl⟩ := List.mem_map.mp m
  refine Bool.eq_false_iff.mpr fun z => quiet p m1 (by simpa [seen] using writable) ?_
  rw [← key x ax, ← key p.1 (high p m1).2]
  exact (memEq32_iff ..).mp z

/-! ### Writing into a block -/

/-- A stored word, as a write into its eight bytes. -/
theorem stored64 {p o v : UInt64} {u : Unit} {s t : SvmState} (h : storeU64 p o v s = .ok u t) (w : (p + o).toNat + 8 < 2 ^ 64) :
    Wrote (p + o).toNat 8 s t := store64_ok.mp h ▸ wrote64 s w

/-- A stored half word, as a write into its four bytes. -/
theorem stored32 {p o : UInt64} {v : UInt32} {u : Unit} {s t : SvmState} (h : storeU32 p o v s = .ok u t) (w : (p + o).toNat + 4 < 2 ^ 64) :
    Wrote (p + o).toNat 4 s t := store32_ok.mp h ▸ wrote32 s w

/-- A stored byte, as a write into its one byte. -/
theorem stored8 {p o : UInt64} {v : UInt8} {u : Unit} {s t : SvmState} (h : storeU8 p o v s = .ok u t) :
    Wrote (p + o).toNat 1 s t := store8_ok.mp h ▸ wrote8 s

/-- `t` came from `s` by writing into the `n` bytes at `b`, outside `[40, m)`, without a call. -/
abbrev Rest (b : UInt64) (m n : Nat) (s t : SvmState) : Prop :=
  Touched (fun x => b.toNat ≤ x ∧ x < b.toNat + 40 ∨ b.toNat + m ≤ x ∧ x < b.toNat + n) s t

theorem Rest.refl {b : UInt64} {m n : Nat} {s : SvmState} : Rest b m n s s := ⟨fun _ _ => rfl, rfl, rfl⟩

theorem Rest.wrote {b : UInt64} {m n a k : Nat} {s t u : SvmState} (r : Rest b m n s t) (w : Wrote a k t u)
    (h : b.toNat + m ≤ a ∧ a + k ≤ b.toNat + n ∨ b.toNat ≤ a ∧ a + k ≤ b.toNat + 40) : Rest b m n s u :=
  ⟨fun x z => (w.mem x (by omega)).trans (r.mem x z), w.sp.trans r.sp, w.calls.trans r.calls⟩

/-- Writes outside a longer block are writes outside a shorter one. -/
theorem Rest.lower {b : UInt64} {m m' n : Nat} {s t : SvmState} (r : Rest b m n s t) (l : m' ≤ m) : Rest b m' n s t :=
  ⟨fun x z => r.mem x fun q => z (by omega), r.sp, r.calls⟩

theorem copy_wrote {p o src : UInt64} {n : Nat} {u : Unit} {s t : SvmState} (h : pubkeyCopy (p + o) src s = .ok u t)
    (l : o.toNat + 32 ≤ n) (w : p.toNat + n < 2 ^ 64) : Wrote p.toNat n s t := by
  have raw {q v : UInt64} {x : SvmState} {y : Unit} {z : SvmState} : rawStoreU64 q v x = .ok y z ↔ z = x.writeU64 q v := put64_ok
  simp only [pubkeyCopy, bind_ok, raw64_ok, raw] at h
  obtain ⟨_, _, ⟨-, rfl⟩, _, _, rfl, _, _, ⟨-, rfl⟩, _, _, rfl, _, _, ⟨-, rfl⟩, _, _, rfl, _, _, ⟨-, rfl⟩, rfl⟩ := h
  have e (k : UInt64) (lk : k.toNat ≤ 24) : (p + o + k).toNat = p.toNat + o.toNat + k.toNat := by
    have e1 : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
    rw [plus (by omega), e1]
  have e0 : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  have e8 := e 8 (by decide); have e16 := e 16 (by decide); have e24 := e 24 (by decide)
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n16 : (16 : UInt64).toNat = 16 := rfl
  have n24 : (24 : UInt64).toNat = 24 := rfl
  have st (x : SvmState) (q v : UInt64) (a : p.toNat ≤ q.toNat) (b : q.toNat + 8 ≤ p.toNat + n) : Wrote p.toNat n x (x.writeU64 q v) :=
    (wrote64 x (by omega)).wide a (by omega)
  exact ((st _ _ _ (by omega) (by omega)).also (st _ _ _ (by omega) (by omega))).also
    ((st _ _ _ (by omega) (by omega)).also (st _ _ _ (by omega) (by omega)))

theorem load8_same {p o : UInt64} {b : UInt8} {s t : SvmState} (h : loadU8 p o s = .ok b t) : t = s := (load8_ok.mp h).2
theorem load64_same {p o v : UInt64} {s t : SvmState} (h : loadU64 p o s = .ok v t) : t = s := (load64_ok.mp h).2

/-- One step of a block: names what it returns, the state after it and its equation, and carries `hh`, that the called
    programs are still the same. -/
macro "nx " x:ident u:ident e:ident " at " h:ident hh:ident : tactic =>
  `(tactic| (have next := bind_ok.mp $h; clear $h; obtain ⟨$x:ident, $u:ident, $e:ident, $h:ident⟩ := next; replace $hh := (handler_ok $e).trans $hh))

end PerpUpG0004.CallFrame
