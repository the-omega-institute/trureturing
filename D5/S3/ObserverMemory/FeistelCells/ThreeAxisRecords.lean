/- GID: D5/S3/ObserverMemory/FeistelCells/ThreeAxisRecords
   generality: I
   mirror-B: D5/B/S3/ObserverMemory/FeistelCells/ThreeAxisRecords
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/ObserverMemory/FeistelCells/ThreeAxisRecords.claim; result=D5/S3/ObserverMemory/FeistelCells/ThreeAxisRecords.result; claim=D5/S3/ObserverMemory/FeistelCells/ThreeAxisRecords.claim
   digest: The 12-bit cell has 4033, 4066, 4087 or 4096 records under a constant flux. -/

import D5.S3.ObserverMemory.FeistelCells.ConstantFlux
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Constant flux: the number of records for three axes

* `recordCount`: the numbers `4033, 4066, 4087, 4096` indexed by `0, 1, 2, 3`.
* `threeAxis_records`: for `d = 3` every class of states with the same record under a constant flux
  is a single state or a pair, and the minimal controlled completion of the single-letter system has
  `recordCount j` states for a flux with `j` bits equal to `1`.
* `result`: the assertion `claim`, that the number of records is a power of two for every constant
  flux, is false. So equality of records is not equality modulo a subspace of the states.

By `sameRecord_classes` the number of records is the number of states that carry the code `2` on
each ambiguous axis. The count runs over the 4096 states of 12 bits. The kernel evaluates sixteen
ticks of all states at once, with one number of 4096 bits for each bit of the state.
-/

set_option linter.style.longLine false
set_option autoImplicit false

namespace D5.S3.ObserverMemory.FeistelCells.ThreeAxisRecords

open D5.S3.ObserverMemory.Prediction.ControlledBehaviorUniversality
open D5.S3.ObserverMemory.FeistelCells.Indistinguishability
open D5.S3.ObserverMemory.FeistelCells.ConstantFlux

section Records

/-- For `d = 3` at most one axis is ambiguous. -/
private theorem ncard_ambiguousAxes_three_le_one (E : Bits 3) (s : State 3) :
    (ambiguousAxes E s).ncard ≤ 1 := by
  rw [Set.ncard_le_one_iff]
  intro i j hi hj
  have h : ∀ i j : ZMod 3, i = j ∨ j = i + 1 ∨ i = j + 1 := by decide
  rcases h i j with h1 | rfl | rfl
  · exact h1
  · exact absurd hj ((sameRecord_classes E).2.2.1 s _ hi)
  · exact absurd hi ((sameRecord_classes E).2.2.1 s _ hj)

/-- For `d = 3` every class of states with the same record is a single state or a pair. -/
private theorem ncard_sameRecord_three (E : Bits 3) (s : State 3) :
    {s' | SameRecord E s s'}.ncard = 1 ∨ {s' | SameRecord E s s'}.ncard = 2 := by
  rw [ncard_sameRecord]
  have h := ncard_ambiguousAxes_three_le_one E s
  interval_cases (ambiguousAxes E s).ncard <;> simp

end Records

section Count

/-- The number of records of the 12-bit cell under a constant flux with `j` bits equal to `1`:
`4033, 4066, 4087, 4096` for `j = 0, 1, 2, 3`. -/
def recordCount : ℕ → ℕ
  | 0 => 4033
  | 1 => 4066
  | 2 => 4087
  | _ => 4096

/-- The twelve bits of a state for `d = 3`: `p₀ p₁ p₂ n₀ n₁ n₂`, then the high and the low bit of
each code. -/
private abbrev Twelve := Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool ×
  Bool × Bool

private def bz (b : Bool) : ZMod 2 := cond b 1 0

private def cd (a b : Bool) : Fin 4 := cond a (cond b 3 2) (cond b 1 0)

private def gb (a b y z : Bool) : Bool := cond a (cond b (!(y && z)) y) b

private def bits3 (x y z : Bool) : Bits 3 := ![bz x, bz y, bz z]

private def toState : Twelve → State 3
  | (p0, p1, p2, n0, n1, n2, a0, b0, a1, b1, a2, b2) =>
    (bits3 p0 p1 p2, bits3 n0 n1 n2, ![cd a0 b0, cd a1 b1, cd a2 b2])

private def tk (e0 e1 e2 : Bool) : Twelve → Twelve
  | (p0, p1, p2, n0, n1, n2, a0, b0, a1, b1, a2, b2) =>
    (n0, n1, n2, xor (xor p0 (gb a0 b0 n1 n2)) e0, xor (xor p1 (gb a1 b1 n2 n0)) e1,
      xor (xor p2 (gb a2 b2 n0 n1)) e2, xor a0 b0, !a0, xor a1 b1, !a1, xor a2 b2, !a2)

private lemma gate_bz : ∀ p a b y z e : Bool,
    bz (xor (xor p (gb a b y z)) e) = bz p + gate (cd a b) (bz y) (bz z) + bz e := by decide

private lemma rot_cd : ∀ a b : Bool, cd (xor a b) (!a) = rot (cd a b) := by decide

private lemma forall_axis {P : ZMod 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ k, P k := by
  intro k
  fin_cases k
  exacts [h0, h1, h2]

private lemma toState_tk (e0 e1 e2 : Bool) (c : Twelve) :
    toState (tk e0 e1 e2 c) = ringTick (bits3 e0 e1 e2) (toState c) := by
  obtain ⟨p0, p1, p2, n0, n1, n2, a0, b0, a1, b1, a2, b2⟩ := c
  refine Prod.ext rfl (Prod.ext (funext (forall_axis ?_ ?_ ?_)) (funext (forall_axis ?_ ?_ ?_)))
  · exact gate_bz p0 a0 b0 n1 n2 e0
  · exact gate_bz p1 a1 b1 n2 n0 e1
  · exact gate_bz p2 a2 b2 n0 n1 e2
  · exact rot_cd a0 b0
  · exact rot_cd a1 b1
  · exact rot_cd a2 b2

private def zb (x : ZMod 2) : Bool := decide (x = 1)

private lemma zb_bz : ∀ b, zb (bz b) = b := by decide

private lemma bz_zb : ∀ x, bz (zb x) = x := by decide

private def hi (m : Fin 4) : Bool := decide (m = 2 ∨ m = 3)

private def lo (m : Fin 4) : Bool := decide (m = 1 ∨ m = 3)

private lemma hi_cd : ∀ a b, hi (cd a b) = a := by decide

private lemma lo_cd : ∀ a b, lo (cd a b) = b := by decide

private lemma cd_hi_lo : ∀ m, cd (hi m) (lo m) = m := by decide

private def twelveEquiv : Twelve ≃ State 3 where
  toFun := toState
  invFun s := (zb (s.1 0), zb (s.1 1), zb (s.1 2), zb (s.2.1 0), zb (s.2.1 1), zb (s.2.1 2),
    hi (s.2.2 0), lo (s.2.2 0), hi (s.2.2 1), lo (s.2.2 1), hi (s.2.2 2), lo (s.2.2 2))
  left_inv := by
    rintro ⟨p0, p1, p2, n0, n1, n2, a0, b0, a1, b1, a2, b2⟩
    change (zb (bz p0), zb (bz p1), zb (bz p2), zb (bz n0), zb (bz n1), zb (bz n2),
      hi (cd a0 b0), lo (cd a0 b0), hi (cd a1 b1), lo (cd a1 b1), hi (cd a2 b2),
      lo (cd a2 b2)) = _
    simp only [zb_bz, hi_cd, lo_cd]
  right_inv := by
    rintro ⟨p, n, u⟩
    refine Prod.ext (funext (forall_axis ?_ ?_ ?_)) (Prod.ext (funext (forall_axis ?_ ?_ ?_))
      (funext (forall_axis ?_ ?_ ?_)))
    exacts [bz_zb _, bz_zb _, bz_zb _, bz_zb _, bz_zb _, bz_zb _, cd_hi_lo _, cd_hi_lo _,
      cd_hi_lo _]

/-- The test at the present tick: an axis with the cyclic code of high bit `a` and low bit `b` sees
the bits `y`, `z` that ambiguity requires. -/
private def okb (a b y z : Bool) : Bool := cond a (cond b (y && !z) false) (cond b y (!y))

private def sel : ZMod 3 → Twelve → Bool :=
  ![fun (_, _, _, _, n1, n2, a0, b0, _, _, _, _) => okb a0 b0 n1 n2,
    fun (_, _, _, n0, _, n2, _, _, a1, b1, _, _) => okb a1 b1 n2 n0,
    fun (_, _, _, n0, n1, _, _, _, _, _, a2, b2) => okb a2 b2 n0 n1]

private lemma okb_iff : ∀ a b y z : Bool, okb a b y z = true ↔ ∃ α : ZMod 3, cd a b = cyc α ∧
    bz y = wave α 0 ∧ (0 = α - 1 → bz z = 0) := by decide

private lemma sel_iff (k : ZMod 3) (c : Twelve) : sel k c = true ↔ ∃ α : ZMod 3,
    (toState c).2.2 k = cyc α ∧ (toState c).2.1 (k + 1) = wave α 0 ∧
      (0 = α - 1 → (toState c).2.1 (k + 2) = 0) := by
  obtain ⟨p0, p1, p2, n0, n1, n2, a0, b0, a1, b1, a2, b2⟩ := c
  revert k
  refine forall_axis ?_ ?_ ?_
  · exact okb_iff a0 b0 n1 n2
  · exact okb_iff a1 b1 n2 n0
  · exact okb_iff a2 b2 n0 n1

/-- An axis is ambiguous and carries a cyclic code exactly if every test succeeds. -/
private lemma ambiguous_iff_sel (e0 e1 e2 : Bool) (c : Twelve) (k : ZMod 3) :
    (k ∈ ambiguousAxes (bits3 e0 e1 e2) (toState c) ∧ (toState c).2.2 k ≠ 2) ↔
      ∀ t : ℕ, sel k ((tk e0 e1 e2)^[t] c) = true := by
  have iter : ∀ t : ℕ, toState ((tk e0 e1 e2)^[t] c) =
      (ringTick (bits3 e0 e1 e2))^[t] (toState c) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', toState_tk, ih]
  have cyc_inj : ∀ a b : ZMod 3, cyc a = cyc b → a = b := by decide
  have shift : ∀ a t : ZMod 3, wave (a - t) 0 = wave a t := by decide
  have shift' : ∀ a t : ZMod 3, t = a - 1 ↔ 0 = a - t - 1 := by decide
  constructor
  · rintro ⟨⟨a, ha⟩, h2⟩ t
    have hc := ha.code.resolve_left h2
    rw [sel_iff, iter]
    refine ⟨a - t, ?_, ?_, fun h => ?_⟩
    · rw [code_orbits.2.2.2.2, hc, code_orbits.2.1]
    · rw [ha.next_eq, shift]
    · exact ha.second_eq t ((shift' a t).2 h)
  · intro h
    obtain ⟨a, ha, -, -⟩ := (sel_iff k _).1 (h 0)
    have ha' : (toState c).2.2 k = cyc a := ha
    refine ⟨⟨a, fun t => ?_, fun t ht => ?_, Or.inr ha'⟩, ha' ▸ code_orbits.2.2.2.1 a⟩
    all_goals
      obtain ⟨b, hb, h1, h2⟩ := (sel_iff k _).1 (h t)
      rw [iter] at hb h1 h2
      rw [code_orbits.2.2.2.2, ha', code_orbits.2.1] at hb
      have hab := cyc_inj _ _ hb
      subst hab
    · rw [h1, shift]
    · exact h2 ((shift' a t).1 ht)

/-! ### Tables

A Boolean function on the 4096 states is stored as a number of 4096 bits. One run of all states at
once then takes a few hundred operations on such numbers. -/

private def code (i : ℕ) : Twelve :=
  (i.testBit 0, i.testBit 1, i.testBit 2, i.testBit 3, i.testBit 4, i.testBit 5, i.testBit 6,
    i.testBit 7, i.testBit 8, i.testBit 9, i.testBit 10, i.testBit 11)

/-- The number `F` is the table of `f`. -/
private def Tab (F : ℕ) (f : ℕ → Bool) : Prop := ∀ i < 2 ^ 12, F.testBit i = f i

private def full : ℕ := 2 ^ 2 ^ 12 - 1

private lemma tab_full : Tab full fun _ => true := by
  intro i hi
  rw [full, Nat.testBit_two_pow_sub_one, decide_eq_true hi]

/-- The table of the bit `j` of the index, on `2 ^ (j + 1 + r)` indices. -/
private def pattern (j : ℕ) : ℕ → ℕ
  | 0 => 2 ^ 2 ^ j * (2 ^ 2 ^ j - 1)
  | r + 1 => 2 ^ 2 ^ (j + 1 + r) * pattern j r + pattern j r

private lemma pattern_spec (j r : ℕ) : pattern j r < 2 ^ 2 ^ (j + 1 + r) ∧
    ∀ i < 2 ^ (j + 1 + r), (pattern j r).testBit i = i.testBit j := by
  induction r with
  | zero =>
    have h2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
    constructor
    · rw [pattern, add_zero, h2, pow_add]
      exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (by positivity) one_pos) (by positivity)
    · intro i hi
      rw [add_zero, h2] at hi
      rw [pattern, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
      by_cases h : i < 2 ^ j
      · rw [Nat.testBit_lt_two_pow h]
        simp [Nat.not_le.2 h]
      · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.1 h)
        have hx : x < 2 ^ j := by omega
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hx]
        simp [hx]
  | succ r ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 : 2 ^ (j + 1 + (r + 1)) = 2 ^ (j + 1 + r) + 2 ^ (j + 1 + r) := by ring
    constructor
    · rw [pattern, h3, pow_add 2 (2 ^ (j + 1 + r)) (2 ^ (j + 1 + r))]
      calc 2 ^ 2 ^ (j + 1 + r) * pattern j r + pattern j r
          < 2 ^ 2 ^ (j + 1 + r) * pattern j r + 2 ^ 2 ^ (j + 1 + r) := Nat.add_lt_add_left h1 _
        _ = 2 ^ 2 ^ (j + 1 + r) * (pattern j r + 1) := by ring
        _ ≤ 2 ^ 2 ^ (j + 1 + r) * 2 ^ 2 ^ (j + 1 + r) := Nat.mul_le_mul_left _ h1
    · intro i hi
      rw [h3] at hi
      rw [pattern, Nat.testBit_two_pow_mul_add _ h1]
      split_ifs with h
      · exact h2 i h
      · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.1 h)
        rw [Nat.add_sub_cancel_left, h2 x (by omega), Nat.testBit_two_pow_add_gt (by omega)]

private lemma tab_pattern (j : ℕ) (hj : j < 12) :
    Tab (pattern j (11 - j)) fun i => i.testBit j := by
  have h := (pattern_spec j (11 - j)).2
  rwa [show j + 1 + (11 - j) = 12 by omega] at h

private abbrev Tables := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- The twelve tables of the states `c 0, …, c 4095`. -/
private def Rep : Tables → (ℕ → Twelve) → Prop
  | (P0, P1, P2, N0, N1, N2, A0, B0, A1, B1, A2, B2), c =>
    (Tab P0 (fun i => (c i).1) ∧ Tab P1 (fun i => (c i).2.1) ∧ Tab P2 (fun i => (c i).2.2.1)) ∧
    (Tab N0 (fun i => (c i).2.2.2.1) ∧ Tab N1 (fun i => (c i).2.2.2.2.1) ∧
      Tab N2 (fun i => (c i).2.2.2.2.2.1)) ∧
    (Tab A0 (fun i => (c i).2.2.2.2.2.2.1) ∧ Tab B0 (fun i => (c i).2.2.2.2.2.2.2.1)) ∧
    (Tab A1 (fun i => (c i).2.2.2.2.2.2.2.2.1) ∧ Tab B1 (fun i => (c i).2.2.2.2.2.2.2.2.2.1)) ∧
    Tab A2 (fun i => (c i).2.2.2.2.2.2.2.2.2.2.1) ∧ Tab B2 (fun i => (c i).2.2.2.2.2.2.2.2.2.2.2)

private def start : Tables :=
  (pattern 0 11, pattern 1 10, pattern 2 9, pattern 3 8, pattern 4 7, pattern 5 6, pattern 6 5,
    pattern 7 4, pattern 8 3, pattern 9 2, pattern 10 1, pattern 11 0)

private lemma rep_start : Rep start code :=
  ⟨⟨tab_pattern 0 (by norm_num), tab_pattern 1 (by norm_num), tab_pattern 2 (by norm_num)⟩,
    ⟨tab_pattern 3 (by norm_num), tab_pattern 4 (by norm_num), tab_pattern 5 (by norm_num)⟩,
    ⟨tab_pattern 6 (by norm_num), tab_pattern 7 (by norm_num)⟩,
    ⟨tab_pattern 8 (by norm_num), tab_pattern 9 (by norm_num)⟩,
    tab_pattern 10 (by norm_num), tab_pattern 11 (by norm_num)⟩

/-- Evaluate a number before it is used. -/
private def force {α : Type} : ℕ → (ℕ → α) → α
  | 0, f => f 0
  | m + 1, f => f (m + 1)

private lemma force_eq {α : Type} (m : ℕ) (f : ℕ → α) : force m f = f m := by
  cases m <;> rfl

private def gateTable (A B Y Z : ℕ) : ℕ := B ^^^ (A &&& (Y &&& (Z ||| (full ^^^ B))))

private def okTable (A B Y Z : ℕ) : ℕ :=
  (full ^^^ (B ^^^ Y)) &&& ((full ^^^ A) ||| (B &&& (full ^^^ Z)))

private def constant (e : Bool) : ℕ := cond e full 0

private lemma tab_constant (e : Bool) : Tab (constant e) fun _ => e := by
  cases e
  · exact fun i _ => Nat.zero_testBit i
  · exact tab_full

private lemma tab_not {A : ℕ} {a : ℕ → Bool} (hA : Tab A a) : Tab (full ^^^ A) fun i => !a i := by
  intro i hi
  rw [Nat.testBit_xor, tab_full i hi, hA i hi, Bool.true_xor]

private lemma tab_xor {A B : ℕ} {a b : ℕ → Bool} (hA : Tab A a) (hB : Tab B b) :
    Tab (A ^^^ B) fun i => xor (a i) (b i) := by
  intro i hi
  rw [Nat.testBit_xor, hA i hi, hB i hi]

private lemma tab_gate {A B Y Z : ℕ} {a b y z : ℕ → Bool} (hA : Tab A a) (hB : Tab B b)
    (hY : Tab Y y) (hZ : Tab Z z) :
    Tab (gateTable A B Y Z) fun i => gb (a i) (b i) (y i) (z i) := by
  intro i hi
  have key : ∀ a b y z : Bool, xor b (a && (y && (z || !b))) = gb a b y z := by decide
  rw [gateTable, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_and, Nat.testBit_or,
    tab_not hB i hi, hA i hi, hB i hi, hY i hi, hZ i hi]
  exact key _ _ _ _

private lemma tab_ok {A B Y Z : ℕ} {a b y z : ℕ → Bool} (hA : Tab A a) (hB : Tab B b)
    (hY : Tab Y y) (hZ : Tab Z z) :
    Tab (okTable A B Y Z) fun i => okb (a i) (b i) (y i) (z i) := by
  intro i hi
  have key : ∀ a b y z : Bool, (!(xor b y) && (!a || (b && !z))) = okb a b y z := by decide
  rw [okTable, Nat.testBit_and, Nat.testBit_or, Nat.testBit_and, tab_not (tab_xor hB hY) i hi,
    tab_not hA i hi, tab_not hZ i hi, hB i hi]
  exact key _ _ _ _

private def tickTables (E0 E1 E2 : ℕ) : Tables → Tables
  | (P0, P1, P2, N0, N1, N2, A0, B0, A1, B1, A2, B2) =>
    (N0, N1, N2, (P0 ^^^ gateTable A0 B0 N1 N2) ^^^ E0, (P1 ^^^ gateTable A1 B1 N2 N0) ^^^ E1,
      (P2 ^^^ gateTable A2 B2 N0 N1) ^^^ E2, A0 ^^^ B0, full ^^^ A0, A1 ^^^ B1, full ^^^ A1,
      A2 ^^^ B2, full ^^^ A2)

private lemma rep_tick (e0 e1 e2 : Bool) {S : Tables} {c : ℕ → Twelve} (h : Rep S c) :
    Rep (tickTables (constant e0) (constant e1) (constant e2) S) fun i => tk e0 e1 e2 (c i) := by
  obtain ⟨P0, P1, P2, N0, N1, N2, A0, B0, A1, B1, A2, B2⟩ := S
  obtain ⟨⟨p0, p1, p2⟩, ⟨n0, n1, n2⟩, ⟨a0, b0⟩, ⟨a1, b1⟩, a2, b2⟩ := h
  exact ⟨⟨n0, n1, n2⟩, ⟨tab_xor (tab_xor p0 (tab_gate a0 b0 n1 n2)) (tab_constant e0),
    tab_xor (tab_xor p1 (tab_gate a1 b1 n2 n0)) (tab_constant e1),
    tab_xor (tab_xor p2 (tab_gate a2 b2 n0 n1)) (tab_constant e2)⟩, ⟨tab_xor a0 b0, tab_not a0⟩,
    ⟨tab_xor a1 b1, tab_not a1⟩, tab_xor a2 b2, tab_not a2⟩

private def selTable : ZMod 3 → Tables → ℕ :=
  ![fun (_, _, _, _, N1, N2, A0, B0, _, _, _, _) => okTable A0 B0 N1 N2,
    fun (_, _, _, N0, _, N2, _, _, A1, B1, _, _) => okTable A1 B1 N2 N0,
    fun (_, _, _, N0, N1, _, _, _, _, _, A2, B2) => okTable A2 B2 N0 N1]

private lemma tab_sel (k : ZMod 3) {S : Tables} {c : ℕ → Twelve} (h : Rep S c) :
    Tab (selTable k S) fun i => sel k (c i) := by
  obtain ⟨P0, P1, P2, N0, N1, N2, A0, B0, A1, B1, A2, B2⟩ := S
  obtain ⟨⟨p0, p1, p2⟩, ⟨n0, n1, n2⟩, ⟨a0, b0⟩, ⟨a1, b1⟩, a2, b2⟩ := h
  revert k
  refine forall_axis ?_ ?_ ?_
  · exact tab_ok a0 b0 n1 n2
  · exact tab_ok a1 b1 n2 n0
  · exact tab_ok a2 b2 n0 n1

/-- The table of the states that pass the test of the axis `k` at `T` successive times, intersected
with `X`. -/
private def passes (k : ZMod 3) (E0 E1 E2 : ℕ) : ℕ → Tables → ℕ → ℕ
  | 0, _, X => X
  | T + 1, (P0, P1, P2, N0, N1, N2, A0, B0, A1, B1, A2, B2), X =>
    force (X &&& selTable k (P0, P1, P2, N0, N1, N2, A0, B0, A1, B1, A2, B2)) fun X' =>
    force ((P0 ^^^ gateTable A0 B0 N1 N2) ^^^ E0) fun Q0 =>
    force ((P1 ^^^ gateTable A1 B1 N2 N0) ^^^ E1) fun Q1 =>
    force ((P2 ^^^ gateTable A2 B2 N0 N1) ^^^ E2) fun Q2 =>
    force (A0 ^^^ B0) fun A0' => force (full ^^^ A0) fun B0' =>
    force (A1 ^^^ B1) fun A1' => force (full ^^^ A1) fun B1' =>
    force (A2 ^^^ B2) fun A2' => force (full ^^^ A2) fun B2' =>
    passes k E0 E1 E2 T (N0, N1, N2, Q0, Q1, Q2, A0', B0', A1', B1', A2', B2') X'

private lemma passes_succ (k : ZMod 3) (E0 E1 E2 T : ℕ) (S : Tables) (X : ℕ) :
    passes k E0 E1 E2 (T + 1) S X =
      passes k E0 E1 E2 T (tickTables E0 E1 E2 S) (X &&& selTable k S) := by
  obtain ⟨P0, P1, P2, N0, N1, N2, A0, B0, A1, B1, A2, B2⟩ := S
  rw [passes]
  simp only [force_eq]
  rfl

private lemma testBit_passes (k : ZMod 3) (e0 e1 e2 : Bool) (T : ℕ) : ∀ {S : Tables}
    {c : ℕ → Twelve} (_ : Rep S c) (X i : ℕ) (_ : i < 2 ^ 12),
    (passes k (constant e0) (constant e1) (constant e2) T S X).testBit i = true ↔
      X.testBit i = true ∧ ∀ t < T, sel k ((tk e0 e1 e2)^[t] (c i)) = true := by
  induction T with
  | zero => intro S c _ X i _; simp [passes]
  | succ T ih =>
    intro S c h X i hi
    rw [passes_succ, ih (rep_tick e0 e1 e2 h) _ i hi, Nat.testBit_and, tab_sel k h i hi,
      Bool.and_eq_true, and_assoc, Nat.forall_lt_succ_left]
    rfl

/-- The table of the states that carry a cyclic code on the ambiguous axis `k`. -/
private def concealed (k : ZMod 3) (e0 e1 e2 : Bool) (T : ℕ) : ℕ :=
  passes k (constant e0) (constant e1) (constant e2) T start full

private lemma concealed_iff (k : ZMod 3) (e0 e1 e2 : Bool) (T i : ℕ) (hi : i < 2 ^ 12) :
    (concealed k e0 e1 e2 T).testBit i = true ↔
      ∀ t < T, sel k ((tk e0 e1 e2)^[t] (code i)) = true := by
  rw [concealed, testBit_passes k e0 e1 e2 T rep_start full i hi, tab_full i hi]
  simp

private lemma settled : ∀ (k : Fin 3) (e0 e1 e2 : Bool),
    concealed k e0 e1 e2 15 = concealed k e0 e1 e2 16 := by
  decide +kernel

/-- The number of bits `1` among the lowest `2 ^ k` bits. -/
private def bitCount : ℕ → ℕ → ℕ
  | 0, F => F % 2
  | k + 1, F => cond (Nat.beq F 0) 0 (force (F % 2 ^ 2 ^ k) fun L => force (F / 2 ^ 2 ^ k) fun H =>
      bitCount k L + bitCount k H)

private lemma bitCount_eq (k F : ℕ) :
    bitCount k F = ∑ i ∈ Finset.range (2 ^ k), (F.testBit i).toNat := by
  induction k generalizing F with
  | zero =>
    rw [bitCount, pow_zero, Finset.sum_range_one, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one F with h | h <;> rw [h] <;> rfl
  | succ k ih =>
    rw [bitCount]
    simp only [force_eq]
    cases h : Nat.beq F 0
    · rw [Bool.cond_false, ih, ih, pow_succ, mul_two, Finset.sum_range_add]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [Nat.testBit_mod_two_pow, decide_eq_true (Finset.mem_range.1 hi), Bool.true_and]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.testBit_div_two_pow, add_comm]
    · rw [Bool.cond_true, Nat.eq_of_beq_eq_true h]
      simp

private lemma count_concealed : ∀ e0 e1 e2 : Bool,
    bitCount 12 (concealed 0 e0 e1 e2 15 ||| (concealed 1 e0 e1 e2 15 |||
      concealed 2 e0 e1 e2 15)) =
      cond e0 (cond e1 (cond e2 0 9) (cond e2 9 30)) (cond e1 (cond e2 9 30) (cond e2 30 63)) := by
  decide +kernel

/-! ### The count -/

private lemma code_injOn : Set.InjOn code {i | i < 2 ^ 12} := by
  intro i hi i' hi' h
  simp only [code, Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine Nat.eq_of_testBit_eq fun j => ?_
  by_cases hj : j < 12
  · interval_cases j <;> assumption
  · have h12 : 2 ^ 12 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hi h12),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hi' h12)]

private lemma exists_code (c : Twelve) : ∃ i < 2 ^ 12, code i = c := by
  classical
  have h1 : ((Finset.range (2 ^ 12)).image code) = Finset.univ := by
    rw [← Finset.card_eq_iff_eq_univ, Finset.card_image_of_injOn, Finset.card_range]
    · simp [Fintype.card_prod]
    · intro i hi i' hi' h
      exact code_injOn (Finset.mem_range.1 hi) (Finset.mem_range.1 hi') h
  obtain ⟨i, hi, h⟩ := Finset.mem_image.1 (h1 ▸ Finset.mem_univ c)
  exact ⟨i, Finset.mem_range.1 hi, h⟩

private lemma forall_of_concealed (e0 e1 e2 : Bool) (k : ZMod 3) (c : Twelve)
    (h : ∀ t < 15, sel k ((tk e0 e1 e2)^[t] c) = true) (t : ℕ) :
    sel k ((tk e0 e1 e2)^[t] c) = true := by
  have step : ∀ c, (∀ t < 15, sel k ((tk e0 e1 e2)^[t] c) = true) →
      ∀ t < 15, sel k ((tk e0 e1 e2)^[t] (tk e0 e1 e2 c)) = true := by
    intro c hc t ht
    obtain ⟨i, hi, rfl⟩ := exists_code c
    rw [← concealed_iff k e0 e1 e2 15 i hi, settled k e0 e1 e2, concealed_iff k e0 e1 e2 16 i hi]
      at hc
    rw [← Function.iterate_succ_apply]
    exact hc _ (by omega)
  have h1 : ∀ t, ∀ r < 15, sel k ((tk e0 e1 e2)^[r] ((tk e0 e1 e2)^[t] c)) = true := by
    intro t
    induction t with
    | zero => exact h
    | succ t ih => rw [Function.iterate_succ_apply']; exact step _ ih
  exact h1 t 0 (by norm_num)

private lemma concealed_iff_ambiguous (e0 e1 e2 : Bool) (i : ℕ) (hi : i < 2 ^ 12) :
    (concealed 0 e0 e1 e2 15 ||| (concealed 1 e0 e1 e2 15 ||| concealed 2 e0 e1 e2 15)).testBit i =
      true ↔ ¬ ∀ k ∈ ambiguousAxes (bits3 e0 e1 e2) (toState (code i)),
        (toState (code i)).2.2 k = 2 := by
  have h : ∀ k, (concealed k e0 e1 e2 15).testBit i = true ↔
      (k ∈ ambiguousAxes (bits3 e0 e1 e2) (toState (code i)) ∧ (toState (code i)).2.2 k ≠ 2) := by
    intro k
    rw [ambiguous_iff_sel, concealed_iff k e0 e1 e2 15 i hi]
    exact ⟨forall_of_concealed e0 e1 e2 k _, fun h t _ => h t⟩
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, h, h, h]
  push Not
  constructor
  · rintro (h1 | h1 | h1)
    exacts [⟨0, h1⟩, ⟨1, h1⟩, ⟨2, h1⟩]
  · rintro ⟨k, h1⟩
    revert h1
    revert k
    exact forall_axis Or.inl (fun h => Or.inr (Or.inl h)) fun h => Or.inr (Or.inr h)

private lemma ncard_concealed (e0 e1 e2 : Bool) :
    {s : State 3 | ¬ ∀ k ∈ ambiguousAxes (bits3 e0 e1 e2) s, s.2.2 k = 2}.ncard =
      cond e0 (cond e1 (cond e2 0 9) (cond e2 9 30)) (cond e1 (cond e2 9 30) (cond e2 30 63)) := by
  set F := concealed 0 e0 e1 e2 15 ||| (concealed 1 e0 e1 e2 15 ||| concealed 2 e0 e1 e2 15) with hF
  have h1 : {s : State 3 | ¬ ∀ k ∈ ambiguousAxes (bits3 e0 e1 e2) s, s.2.2 k = 2} =
      (fun i => twelveEquiv (code i)) ''
        ↑((Finset.range (2 ^ 12)).filter fun i => F.testBit i = true) := by
    ext s
    obtain ⟨c, rfl⟩ := twelveEquiv.surjective s
    obtain ⟨i, hi, rfl⟩ := exists_code c
    constructor
    · intro h
      refine ⟨i, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, ?_⟩), rfl⟩
      exact (concealed_iff_ambiguous e0 e1 e2 i hi).2 h
    · rintro ⟨i', hi', h⟩
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hi')
      rw [← h]
      exact (concealed_iff_ambiguous e0 e1 e2 i' (Finset.mem_range.1 h2)).1 h3
  have h2 : Set.InjOn (fun i => twelveEquiv (code i))
      ↑((Finset.range (2 ^ 12)).filter fun i => F.testBit i = true) := by
    intro i hi i' hi' h
    exact code_injOn (Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).1)
      (Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hi')).1) (twelveEquiv.injective h)
  rw [h1, h2.ncard_image, Set.ncard_coe_finset, ← count_concealed, bitCount_eq, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases F.testBit i <;> rfl

private theorem card_completion_three (E : Bits 3) :
    Nat.card (ControlledCompletion (fun (_ : Unit) => ringTick E) output) =
      recordCount (Finset.univ.filter fun k => E k = 1).card := by
  have h5 : ∀ e0 e1 e2 : Bool,
      recordCount (Finset.univ.filter fun k => bits3 e0 e1 e2 k = 1).card +
        cond e0 (cond e1 (cond e2 0 9) (cond e2 9 30)) (cond e1 (cond e2 9 30) (cond e2 30 63)) =
          4096 := by decide
  obtain ⟨e0, e1, e2, rfl⟩ : ∃ e0 e1 e2, E = bits3 e0 e1 e2 :=
    ⟨zb (E 0), zb (E 1), zb (E 2), (funext (forall_axis (bz_zb _) (bz_zb _) (bz_zb _))).symm⟩
  have h1 := Set.ncard_add_ncard_compl
    {s : State 3 | ∀ k ∈ ambiguousAxes (bits3 e0 e1 e2) s, s.2.2 k = 2}
  have h2 : {s : State 3 | ∀ k ∈ ambiguousAxes (bits3 e0 e1 e2) s, s.2.2 k = 2}ᶜ =
      {s : State 3 | ¬ ∀ k ∈ ambiguousAxes (bits3 e0 e1 e2) s, s.2.2 k = 2} := rfl
  have h3 : Nat.card (State 3) = 4096 := by
    rw [Nat.card_congr twelveEquiv.symm, Nat.card_eq_fintype_card]
    simp [Fintype.card_prod]
  rw [h2, ncard_concealed, h3] at h1
  rw [(sameRecord_classes _).2.2.2]
  exact Nat.add_right_cancel (h1.trans (h5 e0 e1 e2).symm)

/-- **Records of the 12-bit cell.** For three axes and every constant flux `E`, the class of each
state under the records of `E` is a single state or a pair, and the minimal controlled completion of
the single-letter system of `E` has exactly `recordCount j` states, that is `4033, 4066, 4087, 4096`
when `E` has `j = 0, 1, 2, 3` bits equal to `1`. -/
theorem threeAxis_records (E : Bits 3) :
    (∀ s : State 3, {s' | SameRecord E s s'}.ncard = 1 ∨ {s' | SameRecord E s s'}.ncard = 2) ∧
    Nat.card (ControlledCompletion (fun (_ : Unit) => ringTick E) output) =
      recordCount (Finset.univ.filter fun k => E k = 1).card :=
  ⟨ncard_sameRecord_three E, card_completion_three E⟩

/-- The assertion that under every constant flux the number of different records of the 12-bit cell
is a power of two. It would hold if the states with equal records were the cosets of a subspace,
that is, if the record were determined by explicit linear maps of the 12 bits. -/
def claim : Prop :=
  ∀ E : Bits 3, ∃ k : ℕ,
    Nat.card (ControlledCompletion (fun (_ : Unit) => ringTick E) output) = 2 ^ k

/-- The number of records is not always a power of two: for the flux `0` it is `4033`. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨k, hk⟩ := h 0
  have h0 : (Finset.univ.filter fun k => (0 : Bits 3) k = 1).card = 0 := by decide
  rw [(threeAxis_records 0).2, h0] at hk
  change 4033 = 2 ^ k at hk
  rcases k with _ | k
  · omega
  · rw [pow_succ] at hk
    omega

end Count

end D5.S3.ObserverMemory.FeistelCells.ThreeAxisRecords
