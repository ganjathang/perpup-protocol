/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Creating a record account, `Wrapper.createRecord`: the orders to the System program and what they leave as it was. Nothing
  is assumed about what the System program does, and the function checks nothing but that its calls succeeded, so nothing
  is said about owner, length or lamports of the account afterwards.

  Before that, what the proofs about whole instructions share: a stretch of the program with its calls, seen from outside,
  as the accounts that it may write and all others, which it leaves alone (`Lets`).
-/
import PerpUpG0004.LpFeesSettled
import PerpUpG0004.ReservationProofs

set_option autoImplicit false

namespace PerpUpG0004.LpCreated

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls
open PerpUpG0004.CallRules (frames_call steady_call address_same Writes)
open PerpUpG0004.CallFrame (Housed Sized Beside Same LockMark Plain Harmless)

/-! ### A stretch of the program, seen from outside -/

/-- From `s` to `t` the called programs and the keys of the accounts of `K` are the same, and every account at `x` beside
    those of `K` keeps the bytes `Inside` it. If `x` is one of `K`, this needs that its key is none of the keys of `W`,
    which are the accounts that the stretch may write. In `t` the accounts of `K` are `Housed`. The stretch itself makes none of
    them a lot or an epoch record, but those of `D`: if no call does (`Harmless`), an account of `K` that is none at the start is none
    at the end. -/
structure Lets (room : UInt64 → Nat) (K W : UInt64 → Prop) (s t : SvmState) (D : UInt64 → Prop := fun _ => False) : Prop where
  setting : settingOf t = settingOf s
  names : ∀ y, K y → readPubkey t (y + 8) = readPubkey s (y + 8)
  spares : ∀ x, Account x → (∀ y, K y → Beside room y x) → (K x → ∀ y, W y → readPubkey s (x + 8) ≠ readPubkey s (y + 8)) → Same x s t
  housed : Housed room K t
  plain : ∀ (U : Pubkey) (x : UInt64), K x → ¬ D x → Harmless U K s x → Plain U s x → Plain U t x

section
variable {room : UInt64 → Nat} {K W V D E : UInt64 → Prop} {s t u : SvmState}

theorem Lets.trans (a : Lets room K W s t D) (b : Lets room K W t u D) (sub : ∀ y, W y → K y) : Lets room K W s u D :=
  ⟨b.setting.trans a.setting, fun y m => (b.names y m).trans (a.names y m), fun x ax bx keys =>
    (a.spares x ax bx keys).trans (b.spares x ax bx fun m y w => by rw [a.names x m, a.names y (sub y w)]; exact keys m y w),
        b.housed, fun U x m d f p => b.plain U x m d (f.of a.setting a.names) (a.plain U x m d f p)⟩

theorem Lets.more (a : Lets room K W s t D) (h : ∀ y, W y → V y) : Lets room K V s t D :=
  ⟨a.setting, a.names, fun x ax bx keys => a.spares x ax bx fun m y w => keys m y (h y w), a.housed, a.plain⟩

/-- A stretch that makes no account a lot or an epoch record is one that makes at most those of `E` one. -/
theorem Lets.allow (a : Lets room K W s t D) (h : ∀ y, D y → E y) : Lets room K W s t E :=
  ⟨a.setting, a.names, a.spares, a.housed, fun U x m d => a.plain U x m fun q => d (h x q)⟩

/-- Steps that leave all accounts as they are. -/
theorem Lets.low (housed : Housed room K s) (e : settingOf t = settingOf s)
    (mem : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → t.mem a = s.mem a) : Lets room K W s t D :=
  ⟨e, fun y m => address_same (housed.accounts y m) fun a r => mem a (by have := (housed.accounts y m).1; have := r.1; omega),
    fun x ax _ _ a r => mem a (by have := ax.1; have := r.1; omega), housed.low e mem,
    fun _ x m _ _ p => p.low (housed.accounts x m) mem⟩

theorem Lets.uses {k : Nat} (housed : Housed room K s) (us : Uses k s t) (e : settingOf t = settingOf s)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) :
    Lets room K W s t D := Lets.low housed e fun a l => us.mem a (by omega)

/-- Writes of the program itself into the data of the account at `p`. If they put the mark of a lot or of an epoch record there,
    the account is one of `D`. -/
theorem Lets.data {p : UInt64} (housed : Housed room K s) (kp : K p) (wp : W p) (e : settingOf t = settingOf s)
    (far : ∀ a : UInt64, a.toNat < p.toNat + 88 ∨ p.toNat + 10328 ≤ a.toNat → t.mem a = s.mem a)
    (mark : (t.readU64 (p + 88) = s.readU64 (p + 88) ∨ ¬ LockMark (t.readU64 (p + 88))) ∨ D p) : Lets room K W s t D := by
  refine ⟨e, fun y m => address_same (housed.accounts y m) fun a r => far a ?_, fun x ax bx keys a r => far a ?_,
      housed.data kp e far, fun U x m d _ q => ?_⟩
  · have r1 := r.1; have r2 := r.2
    rcases (housed.beside p y kp m).1 with e | d | d
    · subst e; omega
    · omega
    · omega
  · have r1 := r.1; have r2 := r.2.1
    rcases (bx p kp).1 with e | d | d
    · subst e; exact absurd rfl (keys kp p wp)
    · omega
    · omega
  · have ax := housed.accounts x m
    rcases mark with mark | own
    · exact q.data ax (housed.beside p x kp m).1 far mark
    · exact q.same ax fun a r => far a (by
        have r1 := r.1; have r2 := r.2.1
        rcases (housed.beside p x kp m).1 with e | c | c
        · exact absurd (e ▸ own) d
        · omega
        · omega)

/-- One order that went out. -/
theorem Lets.sent {size : Nat} {o : Order} (h : Sent size o s t) (housed : Housed room K s) (sub : ∀ a ∈ o.accounts, K a.1)
    (writes : ∀ a ∈ o.accounts, a.2.1 ≠ 0 → W a.1) : Lets room K W s t D := by
  obtain ⟨there, same, -, plain⟩ := h.steady K sub room housed
  refine ⟨h.setting, fun y m => address_same (housed.accounts y m) (same y m (housed.accounts y m)), fun x ax bx keys => ?_, there,
    fun U x m _ => plain U x m⟩
  refine h.frames room x (fun y m => ?_) ax (fun y m => ?_) fun m y w => ?_
  · obtain ⟨a, m1, rfl⟩ := List.mem_map.mp m
    exact housed.sized _ (sub a m1)
  · obtain ⟨a, m1, rfl⟩ := List.mem_map.mp m
    exact bx _ (sub a m1)
  · obtain ⟨a, m1, w1, rfl⟩ := w
    obtain ⟨b, m2, e⟩ := List.mem_map.mp m
    exact keys (e ▸ sub b m2) _ (writes a m1 w1)
end

/-! ### An order with any data -/

/-- An order to the program at `program`: these accounts, this length of data, and data of which `data` holds in the memory
    of the call. -/
def Raw (program : UInt64) (accounts : List Seat) (len : UInt64) (data : (UInt64 → UInt8) → UInt64 → Prop) : Calls := fun m inv =>
  inv.progKeyPtr = program + 8 ∧ inv.metasLen.toNat = accounts.length ∧ decodeCpiMetas m inv.metasPtr accounts.length = accounts.map seen ∧
    inv.dataLen = len ∧ data m inv.dataPtr ∧ InfosOf (accounts.map Prod.fst) inv

/-- **An order with any data goes out as it stands in the block**, once. -/
theorem raw_runs {s u : SvmState} {b i d n len seeds q : UInt64} {size : Nat} {o : Order} {data : (UInt64 → UInt8) → UInt64 → Prop} (us : Uses size s u)
    (same : settingOf u = settingOf s) (e : b.toNat + size = s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (rows : Rows u (b + 40) (b + i) o.accounts) (hd : Head u b (o.program + 8) (b + 40) n (b + d) len) (hn : n.toNat = o.accounts.length)
    (dat : data u.mem (b + d)) (room : i.toNat + 56 * o.accounts.length ≤ size) (high : ∀ a ∈ o.accounts, Account a.1) :
    Runs [Raw o.program o.accounts len data] (Sent size o s) (sysInvokeSignedC b (b + i) n seeds q >>= fun rc => SolanaM.require (rc == 0) rc) u := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  obtain ⟨h1, h2, h3, h4, h5⟩ := hd
  have bi : (b + i).toNat = b.toNat + i.toNat := plus (by omega)
  have metas : decodeCpiMetas u.mem (callOf u b (b + i) n seeds q).metasPtr o.accounts.length = o.accounts.map seen :=
    (congrArg (fun q => decodeCpiMetas u.mem q o.accounts.length) h2).trans (rows_metas _ rows)
  have count : (callOf u b (b + i) n seeds q).metasLen.toNat = o.accounts.length := (congrArg UInt64.toNat h3).trans hn
  refine ⟨.call ⟨h1, count, metas, h5, (congrArg (data u.mem) h4).mpr dat, fun info m => ?_⟩ (fun rc t _ n => ⟨quiet _ _, rc, t, by rw [beq_false_of_ne n]; rfl⟩)
    fun _ _ _ _ => .quiet (quiet _ _), fun _ t run => ?_⟩
  · change info ∈ decodeCpiInfos u.mem (b + i) n.toNat at m
    rw [hn] at m
    obtain ⟨a, m1, m2, -, -⟩ := rows_infos _ rows (by omega) info m
    exact ⟨a.1, List.mem_map.mpr ⟨a, m1, rfl⟩, m2⟩
  obtain ⟨rc, t', call, z0⟩ := bind_ok.mp run
  obtain ⟨z, rfl⟩ := require_ok.mp z0
  obtain ⟨-, sp⟩ := call_recorded call (eq_of_beq z)
  have listing := rows_listing (q := q) (seeds := seeds) rows hn (by omega) high
  refine ⟨⟨fun x k l => (call_keeps call l fun info m => ?_).trans (us.mem x
      k), by rw [sp]; exact us.low, by rw [sp]; exact us.room⟩, (call_setting call).trans same,
    frames_call us same top call listing (fun w mine writable => ?_) ?_, fun K sub => steady_call us same top call (listing.mono fun y m => ?_)⟩
  · change info ∈ decodeCpiInfos u.mem (b + i) n.toNat at m
    rw [hn] at m
    obtain ⟨a, m1, m2, m3, m4⟩ := rows_infos _ rows (by omega) info m
    have up := high a m1
    have u1 := up.1; have u2 := up.2
    have e72 : (a.1 + 72).toNat = a.1.toNat + 72 := plus (by simp; omega)
    rw [m2]
    omega
  · rw [count, metas] at mine
    obtain ⟨a, m1, rfl⟩ := List.mem_map.mp mine
    exact ⟨a.1, ⟨a, m1, by simpa [seen] using writable, rfl⟩, rfl⟩
  · rintro _ ⟨a, m, -, rfl⟩
    exact high a m
  · obtain ⟨a, m1, rfl⟩ := List.mem_map.mp m
    exact sub a m1

/-! ### The three orders to the System program -/

/-- `Transfer` (2): `amount` lamports from `payer` to `target`. The order names the payer as signer. -/
def fundOrder (system payer target amount : UInt64) : Calls :=
  Raw system [(payer, 1, 1), (target, 1, 0)] 12 fun m d => memReadU32 m d = 2 ∧ memReadU64 m (d + 4) = amount

/-- `Allocate` (8): `size` bytes for `target`. The order names the target as signer. -/
def allocateOrder (system target size : UInt64) : Calls :=
  Raw system [(target, 1, 1)] 12 fun m d => memReadU32 m d = 8 ∧ memReadU64 m (d + 4) = size

/-- `Assign` (1): `target` goes to the program with the id `owner`. The order names the target as signer. -/
def assignOrder (system target : UInt64) (owner : Pubkey) : Calls :=
  Raw system [(target, 1, 1)] 36 fun m d => memReadU32 m d = 1 ∧
    (⟨memReadU64 m (d + 4), memReadU64 m (d + 12), memReadU64 m (d + 20), memReadU64 m (d + 28)⟩ : Pubkey) = owner

/-- The orders that create a record account at `target`, which holds `held` lamports: the transfer of what is missing to
    `fund`, none if nothing is, then the allocation and the assignment. -/
def creation (system payer target held fund size : UInt64) (owner : Pubkey) : List Calls :=
  (if held < fund then [fundOrder system payer target (fund - held)] else []) ++ [allocateOrder system target size, assignOrder system target owner]

/-- The twelve bytes of a transfer or of an allocation: a number and a word. -/
theorem twelve {s : SvmState} {p p4 v : UInt64} {op : UInt32} (e : p4.toNat = p.toNat + 4) (w : p.toNat + 12 < 2 ^ 64) :
    ((s.writeU32 p op).writeU64 p4 v).readU32 p = op ∧ ((s.writeU32 p op).writeU64 p4 v).readU64 (p + 4) = v ∧
      Wrote p.toNat 12 s ((s.writeU32 p op).writeU64 p4 v) := by
  have q : p + 4 = p4 := UInt64.toNat_inj.mp (by rw [plus (by simp; omega), e]; rfl)
  have w1 := wrote32 s (p := p) (v := op) (by omega)
  have w2 := wrote64 (s.writeU32 p op) (p := p4) (v := v) (by omega)
  refine ⟨?_, by rw [q, SvmState.readU64_writeU64_same], (w1.wide (Nat.le_refl _) (by omega)).also (w2.wide (by omega) (by omega))⟩
  exact (read32_same (by omega) fun x a b => w2.mem x (by omega)).trans (readU32_writeU32_same ..)

/-- The accounts are in the block and the data behind them; `t` is the block with the head of the call. -/
theorem laid_runs {s s0 s1 s2 u : SvmState} {b i d len cnt seeds q : UInt64} {size : Nat} {o : Order} {v : Unit} {data : (UInt64 → UInt8) → UInt64 → Prop}
    (us : Uses size s s0) (e : b.toNat + size = s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (f : Filled s0 s1 b i d.toNat o.accounts)
    (w : Wrote (b.toNat + d.toNat) len.toNat s1 s2) (hd : writeInstruction b (o.program + 8) (b + 40) cnt (b + d) len s2 = .ok v u)
    (same : settingOf u = settingOf s) (hn : cnt.toNat = o.accounts.length)
    (c : 40 + 16 * o.accounts.length ≤ i.toNat ∧ i.toNat + 56 * o.accounts.length ≤ d.toNat ∧ d.toNat + len.toNat ≤ size)
    (dat : ∀ m : UInt64 → UInt8, (∀ x : UInt64, b.toNat + 40 ≤ x.toNat → m x = s2.mem x) → data m (b + d)) (high : ∀ a ∈ o.accounts, Account a.1) :
    Runs [Raw o.program o.accounts len data] (Sent size o s) (sysInvokeSignedC b (b + i) cnt seeds q >>= fun rc => SolanaM.require (rc == 0) rc) u := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  obtain ⟨c1, c2, c3⟩ := c
  have b40 : (b + 40).toNat = b.toNat + 40 := plus (n := 40) (by simp; omega)
  have bi : (b + i).toNat = b.toNat + i.toNat := plus (by omega)
  obtain ⟨head, w5⟩ := head_ok hd (by omega)
  have after := w.touched.trans w5.touched
  have all := f.only.trans after
  have use : Uses size s u := ⟨fun x k => (all.mem x (by omega)).trans (us.mem x k), by rw [all.sp]; exact us.low, by rw [all.sp]; exact us.room, all.calls.trans us.calls⟩
  exact raw_runs use same e top (rows_keep after _ f.rows (by omega) (by omega) (fun x h => by omega) (fun x h => by omega)) head hn
    (dat _ fun x l => w5.mem x (by omega)) (by omega) high

theorem transfer_runs {system payer target amount : UInt64} {s : SvmState} (room : 200 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (a1 : Account payer) (a2 : Account target) :
    Runs [fundOrder system payer target amount] (Sent 200 ⟨system, [(payer, 1, 1), (target, 1, 0)], 2, none⟩ s) (systemTransfer system payer target amount) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold systemTransfer
  refine .next fun b s0 al => .next fun _ s1 d1 => .next fun _ s2 d2 => .next fun _ s3 m1 => .next fun _ s4 m2 => .next fun _ s5 i1 => .next fun _ s6 i2 => .next fun _ u hd => ?_
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) (by simp; omega)
  have n : (200 : UInt64).toNat = 200 := rfl
  have handled : settingOf u = settingOf s := (setting_ok hd).trans <| (setting_ok i2).trans <| (setting_ok i1).trans <|
      (setting_ok m2).trans <| (setting_ok m1).trans <|
    (setting_ok d2).trans <| (setting_ok d1).trans (setting_ok al)
  have ad (o : UInt64) (l : o.toNat ≤ 199) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  have b40 : (b + 40).toNat = b.toNat + 40 := ad 40 (by decide)
  have b56 : (b + 56).toNat = b.toNat + 56 := ad 56 (by decide)
  have b72 : (b + 72).toNat = b.toNat + 72 := ad 72 (by decide)
  have b80 : (b + 72 + 8).toNat = b.toNat + 80 := by rw [UInt64.add_assoc]; exact ad 80 (by decide)
  have b128 : (b + 128).toNat = b.toNat + 128 := ad 128 (by decide)
  have b184 : (b + 184).toNat = b.toNat + 184 := ad 184 (by decide)
  have b188 : (b + 188).toNat = b.toNat + 188 := ad 188 (by decide)
  have q4 : b + 184 + 4 = b + 188 := by rw [UInt64.add_assoc]; rfl
  have q16 : b + 40 + 16 = b + 56 := by rw [UInt64.add_assoc]; rfl
  have q72 : b + 72 + 56 = b + 128 := by rw [UInt64.add_assoc]; rfl
  obtain rfl := store32_ok.mp d1
  obtain rfl := store64_ok.mp d2
  rw [UInt64.add_zero, q4] at m1
  rw [q16] at m2
  rw [q72] at i2
  obtain ⟨r32, r64, wd⟩ := twelve (s := s0) (p := b + 184) (p4 := b + 188) (v := amount) (op := 2) (by omega) (by omega)
  generalize (s0.writeU32 (b + 184) 2).writeU64 (b + 188) amount = v at r32 r64 wd m1
  have k1 := entry_ok m1 (by omega)
  have k2 := entry_ok m2 (by omega)
  have k3 := info_ok i1 (by omega)
  have k4 := info_ok i2 (by omega)
  have t2 := k2.2.touched; have t3 := k3.2.touched; have t4 := k4.2.touched
  have all := ((k1.2.touched.trans t2).trans t3).trans t4
  have f : Filled v s6 b 72 (184 : UInt64).toNat [(payer, 1, 1), (target, 1, 0)] := by
    refine ⟨⟨⟨((k1.1.keep t2 (by omega) (fun x h => by omega)).keep t3 (by omega) (fun x h => by omega)).keep t4 (by omega) (fun x h => by omega),
        t4.word k3.1 (by omega) (fun x h => by omega)⟩, ⟨?_, ?_⟩, trivial⟩, ⟨fun x h => all.mem x (by have : (184 : UInt64).toNat = 184 := rfl; omega), all.sp, all.calls⟩⟩
    · rw [q16]; exact (k2.1.keep t3 (by omega) (fun x h => by omega)).keep t4 (by omega) (fun x h => by omega)
    · rw [q72]; exact k4.1
  have usv : Uses 200 s v := us.wrote wd (by omega)
  refine laid_runs (o := ⟨system, [(payer, 1, 1), (target, 1, 0)], 2, none⟩) (i := 72) (d := 184) (len := 12) usv e top f ⟨fun _ _ => rfl, rfl, rfl⟩ hd handled rfl (by simp) (fun m same => ?_)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨a1, a2⟩)
  constructor
  · refine Eq.trans ?_ r32
    exact read32_same (s := v) (t := { v with mem := m }) (by omega) fun x l h => (same x (by omega)).trans (all.mem x (by omega))
  · refine Eq.trans ?_ r64
    exact read64_same (s := v) (t := { v with mem := m }) (by rw [q4]; omega) fun x l h => by rw [q4] at l h; exact (same x (by omega)).trans (all.mem x (by omega))

theorem one_seat {b target : UInt64} {o p : Unit} {s v w : SvmState} (h1 : writeMeta (b + 40) target 1 1 s = .ok o v)
    (h2 : writeAccountInfo (b + 56) target v = .ok p w) (z : b.toNat + 112 < 2 ^ 64) : Filled s w b 56 112 [(target, 1, 1)] :=
  Filled.start.add (c := 0) h1 h2 rfl rfl (by decide) z

theorem allocate_runs {system target size seeds : UInt64} {s : SvmState} (room : 128 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (a1 : Account target) :
    Runs [allocateOrder system target size] (Sent 128 ⟨system, [(target, 1, 1)], 8, none⟩ s) (allocateSigned system target size seeds) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold allocateSigned
  refine .next fun b s0 al => .next fun _ s1 m1 => .next fun _ s2 i1 => .next fun _ s3 d1 => .next fun _ s4 d2 => .next fun _ u hd => ?_
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) (by simp; omega)
  have n : (128 : UInt64).toNat = 128 := rfl
  have handled : settingOf u = settingOf s := (setting_ok hd).trans <| (setting_ok d2).trans <| (setting_ok d1).trans <|
      (setting_ok i1).trans <|
    (setting_ok m1).trans (setting_ok al)
  have b112 : (b + 112).toNat = b.toNat + 112 := plus (n := 112) (by simp; omega)
  have b116 : (b + 116).toNat = b.toNat + 116 := plus (n := 116) (by simp; omega)
  have q4 : b + 112 + 4 = b + 116 := by rw [UInt64.add_assoc]; rfl
  obtain rfl := store32_ok.mp d1
  obtain rfl := store64_ok.mp d2
  obtain ⟨r32, r64, wd⟩ := twelve (s := s2) (p := b + 112) (p4 := b + 116) (v := size) (op := 8) (by omega) (by omega)
  rw [b112] at wd
  refine laid_runs (o := ⟨system, [(target, 1, 1)], 8, none⟩) (i := 56) (d := 112) (len := 12) us e top (one_seat m1 i1 (by omega)) wd hd handled rfl (by simp) (fun m same => ?_)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact a1)
  generalize (s2.writeU32 (b + 112) 8).writeU64 (b + 116) size = v at r32 r64 same
  constructor
  · refine Eq.trans ?_ r32
    exact read32_same (s := v) (t := { v with mem := m }) (by omega) fun x l h => same x (by omega)
  · refine Eq.trans ?_ r64
    exact read64_same (s := v) (t := { v with mem := m }) (by rw [q4]; omega) fun x l h => by rw [q4] at l h; exact same x (by omega)

/-- The id of the program may lie anywhere above the stack in use. -/
theorem assign_runs {system target program seeds : UInt64} {s : SvmState} (room : 152 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (a1 : Account target)
    (own : Near s program) :
    Runs [assignOrder system target (readPubkey s program)] (Sent 152 ⟨system, [(target, 1, 1)], 1, none⟩ s) (assignSigned system target program seeds) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have o1 := own.1; have o2 := own.2
  unfold assignSigned
  refine .next fun b s0 al => .next fun _ s1 m1 => .next fun _ s2 i1 => .next fun _ s3 d1 => .next fun _ s4 d2 => .next fun _ u hd => ?_
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) (by simp; omega)
  have n : (152 : UInt64).toNat = 152 := rfl
  have handled : settingOf u = settingOf s := (setting_ok hd).trans <| (setting_ok d2).trans <| (setting_ok d1).trans <|
      (setting_ok i1).trans <|
    (setting_ok m1).trans (setting_ok al)
  have b112 : (b + 112).toNat = b.toNat + 112 := plus (n := 112) (by simp; omega)
  have b116 : (b + 116).toNat = b.toNat + 116 := plus (n := 116) (by simp; omega)
  obtain rfl := store32_ok.mp d1
  have w1 := wrote32 s2 (p := b + 112) (v := 1) (by omega)
  obtain ⟨k0, k8, k16, k24, wc⟩ := ReservationProofs.copy_words d2 (by omega) (by omega) (by omega)
  have wd : Wrote (b.toNat + 112) (36 : UInt64).toNat s2 s4 := by
    have n36 : (36 : UInt64).toNat = 36 := rfl
    exact (w1.wide (by omega) (by omega)).also (wc.wide (by omega) (by omega))
  refine laid_runs (o := ⟨system, [(target, 1, 1)], 1, none⟩) (i := 56) (d := 112) (len := 36) us e top (one_seat m1 i1 (by omega)) wd hd handled rfl (by simp) (fun m same => ?_)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact a1)
  have q (j k : UInt64) (h : 112 + j = 116 + k) : b + 112 + j = b + 116 + k := by rw [UInt64.add_assoc, h, UInt64.add_assoc]
  have at' (k : UInt64) (l : k.toNat ≤ 24) : (b + 116 + k).toNat = b.toNat + 116 + k.toNat := by rw [plus (by omega), b116]
  have src (k : UInt64) (l : k.toNat ≤ 24) : (program + k).toNat = program.toNat + k.toNat := plus (by omega)
  have f := one_seat m1 i1 (by omega)
  have from' (k : UInt64) (l : k.toNat ≤ 24) (h : s4.readU64 (b + 116 + k) = (s2.writeU32 (b + 112) 1).readU64 (program + k)) :
      memReadU64 m (b + 116 + k) = s.readU64 (program + k) := by
    have x1 := at' k l; have x2 := src k l
    have e1 : memReadU64 m (b + 116 + k) = s4.readU64 (b + 116 + k) := read64_same (s := s4) (t := { s4 with mem := m }) (by omega) fun x h _ => same x (by omega)
    rw [e1, h, w1.r64 (by omega) (by omega), f.word (by omega) (by omega)]
    exact us.r64 (by omega) (by omega)
  refine ⟨?_, ?_⟩
  · refine Eq.trans ?_ (readU32_writeU32_same s2 (b + 112) 1)
    exact read32_same (s := s2.writeU32 (b + 112) 1) (t := { s2 with mem := m }) (by omega) fun x l h => (same x (by omega)).trans (wc.mem x (by omega))
  · have z4 := from' 0 (by decide) (by rw [UInt64.add_zero, UInt64.add_zero]; exact k0)
    rw [UInt64.add_zero program] at z4
    show (⟨_, _, _, _⟩ : Pubkey) = ⟨_, _, _, _⟩
    rw [q 4 0 (by decide), q 12 8 (by decide), q 20 16 (by decide), q 28 24 (by decide), z4, from' 8 (by decide) k8, from' 16 (by decide) k16, from' 24 (by decide) k24]

/-! ### A record account -/

/-- What `createRecord` leaves: used stack, called programs and recorded lengths. If the accounts of `K` are `Housed`,
    payer and target among them, `Lets` says which accounts keep their bytes. -/
structure Made (payer target : UInt64) (s t : SvmState) : Prop where
  ran : Ran 480 s t
  setting : settingOf t = settingOf s
  lets : ∀ (room : UInt64 → Nat) (K : UInt64 → Prop), Housed room K s → K payer → K target →
      Lets room K (fun y => y = payer ∨ y = target) s t

theorem Made.sent {size : Nat} {payer target : UInt64} {o : Order} {s t : SvmState} (h : Sent size o s t) (l : size ≤ 480)
    (of : ∀ a ∈ o.accounts, a.1 = payer ∨ a.1 = target) : Made payer target s t :=
  ⟨⟨h.ran.mem, h.ran.low, Nat.le_trans h.ran.room (by omega)⟩, h.setting, fun room K housed k1 k2 =>
      Lets.sent h housed (fun a m => by
    rcases of a m with e | e <;> rw [e] <;> assumption) fun a m _ => of a m⟩

/-- **Creating a record account.** Whether it fails or not, it makes at most these calls to the program at `system`, in
    this sequence: the transfer of the lamports that are missing to `fund`, the allocation of `size` bytes and the assignment
    to the id `owner`. If it succeeds, all of them succeeded, and `Made` says what they left. The id is what stands at
    `program` when the assignment goes out; it is that of the entry if `program` lies beside accounts that are `Housed` at
    the entry, payer and target among them, and is none of them. The function checks nothing about the account itself. -/
theorem create_within {payer system target program fund size seeds : UInt64} {s : SvmState} (room : 480 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (a1 : Account payer) (a2 : Account target) (own : Near s program) :
    ∃ owner, Runs (creation system payer target (s.readU64 (target + 72)) fund size owner)
      (fun t => Made payer target s t ∧ ∀ (big : UInt64 → Nat) (K : UInt64 → Prop), Housed big K s → K payer → K target →
          Account program →
        (∀ y, K y → Beside big y program) → ¬ K program → owner = readPubkey s program)
      (createRecord payer system target program fund size seeds) s := by
  have funded : Runs (if s.readU64 (target + 72) < fund then [fundOrder system payer target (fund - s.readU64 (target + 72))] else [])
      (fun t => t = s ∨ Sent 200 ⟨system, [(payer, 1, 1), (target, 1, 0)], 2, none⟩ s t) (fundAddress payer target system fund) s := by
    unfold fundAddress
    refine .next fun held s0 h => ?_
    obtain ⟨rfl, r⟩ := load64_ok.mp (show loadU64 target 72 s = .ok held s0 from h)
    obtain rfl := r.symm
    by_cases c : s.readU64 (target + 72) < fund
    · rw [ite_eq_left c, ite_eq_left c]
      have k := transfer_runs (system := system) (amount := fund - s.readU64 (target + 72)) (by omega) top a1 a2
      exact ⟨k.1, fun a t r => .inr (k.2 a t r)⟩
    · rw [ite_eq_right c, ite_eq_right c]
      exact .done fun _ t e => .inl (pure_ok.mp e).2
  have sub {K : UInt64 → Prop} (k1 : K payer) (k2 : K target) : ∀ y, y = payer ∨ y = target → K y := by rintro y (rfl | rfl) <;> assumption
  unfold createRecord creation
  refine LpFeesSettled.Runs.pick funded.1 fun _ t e => ?_
  have first : Ran 200 s t ∧ settingOf t = settingOf s := by
    rcases funded.2 _ _ e with rfl | h
    · exact ⟨⟨fun _ _ _ => rfl, Nat.le_refl _, by omega⟩, rfl⟩
    · exact ⟨h.ran, h.setting⟩
  have one (big : UInt64 → Nat) (K : UInt64 → Prop) (housed : Housed big K s) (k1 : K payer) (k2 : K target) :
      Lets big K (fun y => y = payer ∨ y = target) s t := by
    rcases funded.2 _ _ e with rfl | h
    · exact Lets.low housed rfl fun _ _ => rfl
    · exact (Made.sent (payer := payer) (target := target) h (by decide) (by simp)).lets big K housed k1 k2
  have q1 := first.1.room; have q2 := first.1.low
  have two := allocate_runs (system := system) (size := size) (seeds := seeds) (s := t) (by omega) (by omega) a2
  refine LpFeesSettled.Runs.pick (k := [allocateOrder system target size]) (F := fun owner => [assignOrder system target owner]) two.1 fun _ u e' => ?_
  have h2 := two.2 _ _ e'
  have q3 := h2.ran.room; have q4 := h2.ran.low
  have half (big : UInt64 → Nat) (K : UInt64 → Prop) (housed : Housed big K s) (k1 : K payer) (k2 : K target) :
      Lets big K (fun y => y = payer ∨ y = target) s u :=
    (one big K housed k1 k2).trans ((Made.sent (payer := payer) (target := target) h2 (by decide) (by simp)).lets big K
        (one big K housed k1 k2).housed k1 k2) (sub k1 k2)
  have three := assign_runs (system := system) (program := program) (seeds := seeds) (s := u) (by omega) (by omega) a2 ⟨by have := own.1; omega, own.2⟩
  refine ⟨readPubkey u program, three.1, fun _ v e'' => ?_⟩
  have h3 := three.2 _ _ e''
  have r := (first.1.trans h2.ran).trans h3.ran
  refine ⟨⟨r, h3.setting.trans (h2.setting.trans first.2), fun big K housed k1 k2 => ?_⟩, fun big K housed k1 k2 ap bp no => ?_⟩
  · exact (half big K housed k1 k2).trans
      ((Made.sent (payer := payer) (target := target) h3 (by decide) (by simp)).lets big K (half big K housed k1 k2).housed k1 k2)
          (sub k1 k2)
  · have k := ((half big K housed k1 k2).spares program ap bp fun m => absurd m no).key (o := 0) ap (by decide)
    rwa [UInt64.add_zero] at k

/-- **What creating a record account keeps.** In an accepted run, with payer and target beside each other and
    their lengths recorded in the state (`Sized`): every account at `x` that is neither of the two and lies
    beside both keeps its header, except the lamports, and the first 4,104 bytes of its data. -/
theorem create_keeps {payer system target program fund size seeds x : UInt64} {s t : SvmState} {u : Unit} {big : UInt64 → Nat} (room : 480 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (a1 : Account payer) (a2 : Account target) (own : Near s program)
    (run : createRecord payer system target program fund size seeds s = .ok u t) (z1 : Sized big s payer) (z2 : Sized big s target)
    (two : Beside big payer target ∧ Beside big target payer) (ax : Account x) (b1 : Beside big payer x) (b2 : Beside big target x) (n1 : x ≠ payer) (n2 : x ≠ target) :
    Same x s t := by
  obtain ⟨owner, h⟩ := create_within (payer := payer) (system := system) (target := target) (program := program)
      (fund := fund) (size := size) (seeds := seeds) room top a1 a2 own
  have made := (h.2 u _ run).1
  have self (y : UInt64) : Beside big y y := ⟨Or.inl rfl, fun h => absurd h (Nat.lt_irrefl _)⟩
  have housed : Housed big (fun y => y = payer ∨ y = target) s :=
    ⟨by rintro y (rfl | rfl) <;> assumption,
      by rintro y x (rfl | rfl) (rfl | rfl) <;> first | exact self _ | exact two.1 | exact two.2,
      by rintro y (rfl | rfl) <;> assumption⟩
  exact (made.lets big _ housed (.inl rfl) (.inr rfl)).spares x ax (by rintro y (rfl | rfl) <;> assumption) fun m => by
    rcases m with e | e
    · exact absurd e n1
    · exact absurd e n2

end PerpUpG0004.LpCreated
