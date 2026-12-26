/- GID: D5/S0/Computability/GuardedRules/ComputedFunctions
   generality: G
   mirror-B: D5/B/S0/Computability/GuardedRules/ComputedFunctions
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Commuting programs compute exactly three explicit families of floor expressions. -/

import D5.S0.Computability.GuardedRules.ReducedSchedules
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify

/-!
# Functions computed by commuting programs

A program has finitely many rules on finitely many registers. Its inputs are written into some of
the registers, constants into the others, and the result is read from one output register once no
rule is enabled. If the rules are reduced and commute, then every schedule gives the same result.
The functions obtained in this way are sums, or a single difference, of capped minima of quotients
`⌊x_i / m_i⌋`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Computability.GuardedRules.ComputedFunctions

open D5.S0.Computability.GuardedRules.Commutation
open D5.S0.Computability.GuardedRules.Commutation.Rule
open D5.S0.Computability.GuardedRules.FiringSequences
open D5.S0.Computability.GuardedRules.ReducedSchedules

/-- A program with `p` inputs: a finite family of rules on finitely many registers, `p` distinct
input registers, constants (used in all registers which are not inputs), and one output register,
which may be an input register. -/
structure Program (p : ℕ) where
  /-- the registers -/
  I : Type
  /-- the names of the rules -/
  J : Type
  finI : Finite I
  finJ : Finite J
  /-- the rules -/
  rule : J → Rule I
  /-- the input registers -/
  input : Fin p ↪ I
  /-- the constants -/
  const : I → ℕ
  /-- the output register -/
  output : I

namespace Program

variable {p : ℕ}

/-- The initial state: `x k` in the `k`-th input register and constants in all others. -/
noncomputable def start (P : Program p) (x : Fin p → ℕ) : P.I →₀ ℕ :=
  haveI := P.finI
  Finsupp.equivFunOnFinite.symm (Function.extend P.input x P.const)

/-- `P` computes `f` under every schedule: from the initial state every maximal firing sequence
is finite, and the output register then holds `f x`. -/
def Computes (P : Program p) (f : (Fin p → ℕ) → ℕ) : Prop :=
  ∀ x, (¬ ∃ σ, IsInfiniteFiring P.rule (P.start x) σ) ∧
    ∀ w, IsMaximalWord P.rule (P.start x) w → run P.rule w (P.start x) P.output = f x

/-- A commuting program: reduced, pairwise distinct, pairwise commuting rules, all `d_j ≠ 0`. -/
def Commuting (P : Program p) : Prop :=
  (∀ j, (P.rule j).Reduced) ∧ (∀ j, (P.rule j).d ≠ 0) ∧ Function.Injective P.rule ∧
    Pairwise fun j t => Function.Commute (P.rule j).T (P.rule t).T

end Program

/-- `min (C, min_{i ∈ S} ⌊x_i / m_i⌋)` with `C ∈ ℕ ∪ {∞}`. -/
noncomputable def floorMin {p : ℕ} (C : ℕ∞) (S : Finset (Fin p)) (m x : Fin p → ℕ) : ℕ :=
  (min C (S.inf fun i => ((x i / m i : ℕ) : ℕ∞))).toNat

/-- Functions `g(x) + ∑_{j < n} b_j min (C_j, min_{i ∈ S_j} ⌊x_i / m_i⌋)` with nonempty, pairwise
disjoint sets `S_j` of inputs, `b_j, m_i ≥ 1` and `C_j ∈ ℕ ∪ {∞}`, where `g` is a constant `c`, or
`g(x) = x_o + c` for an input `o` in none of the `S_j`. -/
def IsFloorSum {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop :=
  ∃ (n : ℕ) (S : Fin n → Finset (Fin p)) (b : Fin n → ℕ) (m : Fin p → ℕ) (C : Fin n → ℕ∞)
    (g : (Fin p → ℕ) → ℕ),
    (∀ j, (S j).Nonempty) ∧ (Pairwise fun j t => Disjoint (S j) (S t)) ∧ (∀ j, 1 ≤ b j) ∧
    (∀ i, 1 ≤ m i) ∧
    ((∃ c, ∀ x, g x = c) ∨ ∃ o c, (∀ j, o ∉ S j) ∧ ∀ x, g x = x o + c) ∧
    ∀ x, f x = g x + ∑ j, b j * floorMin (C j) (S j) m x

/-- Functions `x_o - m₀ min (⌊x_o / m₀⌋, C, min_{i ∈ S} ⌊x_i / m_i⌋)` with `m₀, m_i ≥ 1` and
`C ∈ ℕ ∪ {∞}`, where `o ∉ S` and `S` may be empty. -/
def IsInputRemainder {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop :=
  ∃ (o : Fin p) (m₀ : ℕ) (C : ℕ∞) (S : Finset (Fin p)) (m : Fin p → ℕ),
    1 ≤ m₀ ∧ (∀ i, 1 ≤ m i) ∧ o ∉ S ∧
    ∀ x, (f x : ℤ) = x o - m₀ * floorMin (min ((x o / m₀ : ℕ) : ℕ∞) C) S m x

/-- Functions `c - m₀ min (C, min_{i ∈ S} ⌊x_i / m_i⌋)` with `m₀, m_i ≥ 1`, `C, c ∈ ℕ` and
`m₀ C ≤ c`, where `S` may be empty. -/
def IsConstantRemainder {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop :=
  ∃ (c m₀ C : ℕ) (S : Finset (Fin p)) (m : Fin p → ℕ),
    1 ≤ m₀ ∧ (∀ i, 1 ≤ m i) ∧ m₀ * C ≤ c ∧ ∀ x, (f x : ℤ) = c - m₀ * floorMin C S m x

section Functions

variable {p : ℕ}

/-- At a register of one guard, a combination of displacements sees one rule only. -/
private theorem finsum_disp_at {I J : Type*} {r : J → Rule I} (hS : Separated r) (c : J → ℕ)
    {t : J} {i : I} (hi : (r t).d i ≠ 0) :
    ∑ᶠ j, (c j : ℤ) * (r j).disp i = -(c t * (r t).d i : ℕ) := by
  rw [finsum_eq_single _ t]
  · rw [disp, (hS.2 t t i).resolve_left hi]; push_cast; ring
  · intro j hj
    rw [disp, (hS.1 j t hj i).resolve_right hi, (hS.2 t j i).resolve_left hi]
    simp

private theorem start_input (P : Program p) (x : Fin p → ℕ) (k : Fin p) :
    P.start x (P.input k) = x k :=
  P.input.injective.extend_apply x P.const k

private theorem start_const (P : Program p) (x : Fin p → ℕ) {i : P.I} (hi : i ∉ Set.range P.input) :
    P.start x i = P.const i :=
  Function.extend_apply' x P.const i hi

private theorem computes_iff {P : Program p} (hP : P.Commuting) (f : (Fin p → ℕ) → ℕ) :
    P.Computes f ↔ ∀ x, (f x : ℤ) = finalState P.rule (P.start x) P.output := by
  classical
  obtain ⟨hred, hd, hinj, hcomm⟩ := hP
  refine forall_congr' fun x => ?_
  obtain ⟨-, -, h1, ⟨w, hw⟩, -, h2⟩ := (halts_of_commuting hred hinj hcomm).2 hd (P.start x)
  constructor
  · rintro ⟨-, h3⟩
    rw [← h3 w hw, (h2 w hw).2]
  · intro h3
    refine ⟨h1, fun w hw => ?_⟩
    have h4 := (h2 w hw).2 P.output
    rw [← h3] at h4
    exact_mod_cast h4

private theorem firingCount_eq_floorMin {I : Type*} {r : Rule I} (hd : r.d ≠ 0) {s : I →₀ ℕ}
    {C : ℕ∞} {S : Finset (Fin p)} {m x : Fin p → ℕ} (hm : ∀ k ∈ S, 1 ≤ m k)
    (h : ∀ n : ℕ, (∀ i, n * r.d i ≤ s i) ↔ ((n : ℕ∞) ≤ C ∧ ∀ k ∈ S, n * m k ≤ x k)) :
    firingCount r s = floorMin C S m x := by
  have h1 : (firingCount r s : ℕ∞) = min C (S.inf fun i => ((x i / m i : ℕ) : ℕ∞)) := by
    refine ENat.eq_of_forall_natCast_le_iff fun n => ?_
    rw [Nat.cast_le, le_firingCount hd, h n, le_min_iff, Finset.le_inf_iff]
    refine and_congr_right fun _ => forall_congr' fun k => forall_congr' fun hk => ?_
    rw [Nat.cast_le, Nat.le_div_iff_mul_le (hm k hk)]
  rw [floorMin, ← h1, ENat.toNat_natCast]

private theorem cap_iff (C : ℕ∞) (n : ℕ) :
    n * (if C = ⊤ then 0 else 1) ≤ C.toNat ↔ (n : ℕ∞) ≤ C := by
  induction C using ENat.recTopCoe with
  | top => simp
  | coe C => simp

/-! ### Every computed function has one of the forms -/

/-- The cap coming from the constant registers of a rule. -/
private noncomputable def cap (P : Program p) (j : P.J) : ℕ∞ :=
  ⨅ i ∈ {i | (P.rule j).d i ≠ 0 ∧ i ∉ Set.range P.input},
    ((P.const i / (P.rule j).d i : ℕ) : ℕ∞)

private theorem le_cap (P : Program p) (j : P.J) (n : ℕ) :
    (n : ℕ∞) ≤ cap P j ↔ ∀ i ∉ Set.range P.input, n * (P.rule j).d i ≤ P.const i := by
  simp only [cap, le_iInf_iff, Set.mem_ofPred_eq, Nat.cast_le]
  refine forall_congr' fun i => ⟨fun h hi => ?_, fun h hi => ?_⟩
  · by_cases h0 : (P.rule j).d i = 0
    · simp [h0]
    · exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h0)).1 (h ⟨h0, hi⟩)
  · exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hi.1)).2 (h hi.2)

/-- The inputs occurring in the guard of a rule. -/
private noncomputable def inputs (P : Program p) (j : P.J) : Finset (Fin p) :=
  Finset.univ.filter fun k => (P.rule j).d (P.input k) ≠ 0

private theorem mem_inputs {P : Program p} {j : P.J} {k : Fin p} :
    k ∈ inputs P j ↔ (P.rule j).d (P.input k) ≠ 0 := by simp [inputs]

private theorem mul_le_start_iff (P : Program p) (j : P.J) (x : Fin p → ℕ) (n : ℕ) :
    (∀ i, n * (P.rule j).d i ≤ P.start x i) ↔
      ((n : ℕ∞) ≤ cap P j ∧ ∀ k ∈ inputs P j, n * (P.rule j).d (P.input k) ≤ x k) := by
  rw [le_cap]
  constructor
  · intro h
    exact ⟨fun i hi => start_const P x hi ▸ h i, fun k _ => start_input P x k ▸ h (P.input k)⟩
  · rintro ⟨h1, h2⟩ i
    by_cases hi : i ∈ Set.range P.input
    · obtain ⟨k, rfl⟩ := hi
      rw [start_input]
      by_cases hk : (P.rule j).d (P.input k) = 0
      · simp [hk]
      · exact h2 k (mem_inputs.2 hk)
    · rw [start_const P x hi]
      exact h1 i hi

private theorem forms_of_computes {P : Program p} (hP : P.Commuting) {f : (Fin p → ℕ) → ℕ}
    (hf : P.Computes f) : IsFloorSum f ∨ IsInputRemainder f ∨ IsConstantRemainder f := by
  classical
  have hval := (computes_iff hP f).1 hf
  obtain ⟨hred, hd, hinj, hcomm⟩ := hP
  have hS := separated_iff.2 ⟨hred, hcomm, fun j t hne h => absurd (hinj h) hne⟩
  have := P.finJ
  have := Fintype.ofFinite P.J
  have hq : ∀ j (m : Fin p → ℕ), (∀ k ∈ inputs P j, m k = (P.rule j).d (P.input k)) → ∀ x,
      firingCount (P.rule j) (P.start x) = floorMin (cap P j) (inputs P j) m x := by
    intro j m hm x
    refine firingCount_eq_floorMin (hd j) (fun k hk => ?_) fun n => ?_
    · rw [hm k hk]; exact Nat.pos_of_ne_zero (mem_inputs.1 hk)
    · rw [mul_le_start_iff]
      refine and_congr_right fun _ => forall_congr' fun k => forall_congr' fun hk => ?_
      rw [hm k hk]
  by_cases ht : ∃ t, (P.rule t).d P.output ≠ 0
  · -- the output register lies in one guard
    right
    obtain ⟨t, ht⟩ := ht
    have hv : ∀ x, (f x : ℤ) = P.start x P.output -
        ((P.rule t).d P.output : ℤ) * firingCount (P.rule t) (P.start x) := by
      intro x
      rw [hval x, finalState, finsum_disp_at hS _ ht]
      push_cast; ring
    by_cases ho : P.output ∈ Set.range P.input
    · left
      obtain ⟨o, ho⟩ := ho
      refine ⟨o, (P.rule t).d P.output, cap P t, (inputs P t).erase o,
        fun k => max 1 ((P.rule t).d (P.input k)), Nat.pos_of_ne_zero ht,
        fun k => le_max_left _ _, Finset.notMem_erase _ _, fun x => ?_⟩
      rw [hv x, ← ho, start_input]
      congr 3
      rw [ho]
      refine firingCount_eq_floorMin (hd t) (fun k _ => le_max_left _ _) fun n => ?_
      have hm : ∀ k, (P.rule t).d (P.input k) ≠ 0 →
          max 1 ((P.rule t).d (P.input k)) = (P.rule t).d (P.input k) := fun k hk => by omega
      rw [mul_le_start_iff, le_min_iff, Nat.cast_le, Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero ht)]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨?_, h1⟩, fun k hk => ?_⟩
        · rw [← ho]; exact h2 o (mem_inputs.2 (ho ▸ ht))
        · have hk' := Finset.mem_of_mem_erase hk
          rw [hm k (mem_inputs.1 hk')]
          exact h2 k hk'
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h2, fun k hk => ?_⟩
        by_cases hko : k = o
        · rw [hko, ho]; exact h1
        · rw [← hm k (mem_inputs.1 hk)]
          exact h3 k (Finset.mem_erase.2 ⟨hko, hk⟩)
    · right
      have hle : cap P t ≤ ((P.const P.output / (P.rule t).d P.output : ℕ) : ℕ∞) :=
        iInf₂_le P.output (show P.output ∈ {i | (P.rule t).d i ≠ 0 ∧ i ∉ Set.range P.input} from
          ⟨ht, ho⟩)
      have hne : cap P t ≠ ⊤ := fun h => ENat.natCast_ne_top _ (top_le_iff.1 (h ▸ hle))
      refine ⟨P.const P.output, (P.rule t).d P.output, (cap P t).toNat, inputs P t,
        fun k => max 1 ((P.rule t).d (P.input k)), Nat.pos_of_ne_zero ht,
        fun k => le_max_left _ _, ?_, fun x => ?_⟩
      · rw [mul_comm]
        exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero ht)).1 (ENat.toNat_le_of_le_natCast hle)
      · rw [hv x, start_const P x ho, ENat.natCast_toNat_eq_self.2 hne, hq t]
        intro k hk
        have := mem_inputs.1 hk
        omega
  · -- the output register lies in no guard
    left
    push Not at ht
    let m : Fin p → ℕ := fun k => max 1 (∑ j, (P.rule j).d (P.input k))
    have hm : ∀ j, ∀ k ∈ inputs P j, m k = (P.rule j).d (P.input k) := by
      intro j k hk
      have h0 := mem_inputs.1 hk
      have h1 : ∑ t, (P.rule t).d (P.input k) = (P.rule j).d (P.input k) :=
        Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun t _ htj =>
          (hS.1 t j htj _).resolve_right h0
      simp only [m, h1]
      omega
    let q : P.J → Prop := fun j => (inputs P j).Nonempty ∧ (P.rule j).a P.output ≠ 0
    let c₀ : ℕ := ∑ j ∈ Finset.univ.filter fun j => ¬ q j, (cap P j).toNat * (P.rule j).a P.output
    let e := (Fintype.equivFin {j // q j}).symm
    have hsum : ∀ x, ∑ j, firingCount (P.rule j) (P.start x) * (P.rule j).a P.output =
        c₀ + ∑ i, (P.rule (e i)).a P.output *
          floorMin (cap P (e i)) (inputs P (e i)) m x := by
      intro x
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ q, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : ¬ q j := (Finset.mem_filter.1 hj).2
        by_cases ha : (P.rule j).a P.output = 0
        · simp [ha]
        · have h1 : inputs P j = ∅ := by
            by_contra h
            exact hj' ⟨Finset.nonempty_iff_ne_empty.2 h, ha⟩
          rw [hq j m (hm j) x, h1]
          simp [floorMin]
      · rw [Finset.sum_subtype (Finset.univ.filter q) (p := q) (by simp), ← e.sum_comp]
        exact Finset.sum_congr rfl fun i _ => by rw [hq _ m (hm _) x, mul_comm]
    have hv : ∀ x, f x = P.start x P.output +
        ∑ j, firingCount (P.rule j) (P.start x) * (P.rule j).a P.output := by
      intro x
      have h1 := hval x
      rw [finalState, finsum_eq_sum_of_fintype] at h1
      zify
      rw [h1]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [disp, ht j]; push_cast; ring
    have hdisj : Pairwise fun i i' => Disjoint (inputs P (e i)) (inputs P (e i')) := by
      intro i i' hii
      rw [Finset.disjoint_left]
      intro k hk hk'
      have hne : ((e i : {j // q j}) : P.J) ≠ e i' := fun h =>
        hii (e.injective (Subtype.ext h))
      rcases hS.1 _ _ hne (P.input k) with h | h
      · exact mem_inputs.1 hk h
      · exact mem_inputs.1 hk' h
    by_cases ho : P.output ∈ Set.range P.input
    · obtain ⟨o, ho⟩ := ho
      refine ⟨_, fun i => inputs P (e i), fun i => (P.rule (e i)).a P.output, m,
        fun i => cap P (e i), fun x => x o + c₀, fun i => (e i).2.1, hdisj,
        fun i => Nat.pos_of_ne_zero (e i).2.2, fun k => le_max_left _ _,
        Or.inr ⟨o, c₀, fun i h => mem_inputs.1 h (by rw [ho]; exact ht _), fun _ => rfl⟩,
        fun x => ?_⟩
      rw [hv x, hsum x, ← add_assoc]
      congr 2
      rw [← ho, start_input]
    · refine ⟨_, fun i => inputs P (e i), fun i => (P.rule (e i)).a P.output, m,
        fun i => cap P (e i), fun x => P.const P.output + c₀, fun i => (e i).2.1, hdisj,
        fun i => Nat.pos_of_ne_zero (e i).2.2, fun k => le_max_left _ _,
        Or.inl ⟨_, fun _ => rfl⟩, fun x => ?_⟩
      rw [hv x, hsum x, ← add_assoc, start_const P x ho]

/-! ### Every form is computed -/

private noncomputable def ofFun {I : Type} [Finite I] (d : I → ℕ) : I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm d

/-- A program with a single rule `(0, d)`, whose guard contains the output register. -/
private theorem single_rule {I : Type} [Finite I] (d : I → ℕ) (inp : Fin p ↪ I) (const : I → ℕ)
    {out : I} (hout : d out ≠ 0) :
    ∃ P : Program p, P.Commuting ∧ ∀ (f : (Fin p → ℕ) → ℕ) (C : (Fin p → ℕ) → ℕ∞)
      (S : Finset (Fin p)) (m : Fin p → ℕ), (∀ k ∈ S, 1 ≤ m k) →
      (∀ x (n : ℕ), (∀ i, n * d i ≤ Function.extend inp x const i) ↔
        ((n : ℕ∞) ≤ C x ∧ ∀ k ∈ S, n * m k ≤ x k)) →
      (∀ x, (f x : ℤ) =
        ((Function.extend inp x const out : ℕ) : ℤ) - d out * floorMin (C x) S m x) →
      P.Computes f := by
  let P : Program p :=
    ⟨I, Unit, inferInstance, inferInstance, fun _ => ⟨0, ofFun d⟩, inp, const, out⟩
  have hd : ∀ j, (P.rule j).d ≠ 0 := fun _ h => hout (DFunLike.congr_fun h out)
  have hP : P.Commuting :=
    ⟨fun _ i => by simp [P], hd, fun _ _ _ => rfl, fun _ _ h => absurd rfl h⟩
  refine ⟨P, hP, fun f C S m hm hC hf => (computes_iff hP f).2 fun x => ?_⟩
  have hq : firingCount (P.rule ()) (P.start x) = floorMin (C x) S m x :=
    firingCount_eq_floorMin (hd ()) hm (hC x)
  rw [hf x, finalState, finsum_eq_single _ () (fun j hj => absurd rfl hj), hq]
  change _ = ((Function.extend inp x const out : ℕ) : ℤ) + _ * (((0 : ℕ) : ℤ) - (d out : ℤ))
  push_cast; ring

private theorem inputRemainder_computed {f : (Fin p → ℕ) → ℕ} (h : IsInputRemainder f) :
    ∃ P : Program p, P.Commuting ∧ P.Computes f := by
  classical
  obtain ⟨o, m₀, C, S, m, hm₀, hm, ho, hf⟩ := h
  let d : Option (Fin p) → ℕ := fun i => i.elim (if C = ⊤ then 0 else 1)
    fun k => if k = o then m₀ else if k ∈ S then m k else 0
  let inp : Fin p ↪ Option (Fin p) := ⟨some, Option.some_injective _⟩
  let const : Option (Fin p) → ℕ := fun _ => C.toNat
  have hin : ∀ (x : Fin p → ℕ) k, Function.extend inp x const (some k) = x k := fun x k =>
    inp.injective.extend_apply x const k
  have hno : ∀ x : Fin p → ℕ, Function.extend inp x const none = C.toNat := fun x =>
    Function.extend_apply' x const none (by simp [inp])
  have hdo : d (some o) = m₀ := by simp [d]
  obtain ⟨P, hP, hcomp⟩ := single_rule d inp const (out := some o) (by omega)
  refine ⟨P, hP, hcomp f (fun x => min ((x o / m₀ : ℕ) : ℕ∞) C) S m (fun k _ => hm k)
    (fun x n => ?_) fun x => ?_⟩
  · rw [Option.forall, hno, le_min_iff, Nat.cast_le, Nat.le_div_iff_mul_le hm₀, ← cap_iff C n]
    simp only [hin]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨by simpa [d] using h2 o, h1⟩, fun k hk => ?_⟩
      have hko : k ≠ o := fun h => ho (h ▸ hk)
      simpa [d, hko, hk] using h2 k
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h2, fun k => ?_⟩
      by_cases hko : k = o
      · subst hko; simpa [d] using h1
      · by_cases hk : k ∈ S
        · simpa [d, hko, hk] using h3 k hk
        · simp [d, hko, hk]
  · rw [hf x, hin, hdo]

private theorem constantRemainder_computed {f : (Fin p → ℕ) → ℕ} (h : IsConstantRemainder f) :
    ∃ P : Program p, P.Commuting ∧ P.Computes f := by
  classical
  obtain ⟨c, m₀, C, S, m, hm₀, hm, hC, hf⟩ := h
  let d : Fin p ⊕ Bool → ℕ := Sum.elim (fun k => if k ∈ S then m k else 0)
    fun b => if b then 1 else m₀
  let inp : Fin p ↪ Fin p ⊕ Bool := ⟨Sum.inl, Sum.inl_injective⟩
  let const : Fin p ⊕ Bool → ℕ := Sum.elim (fun _ => 0) fun b => if b then C else c
  have hin : ∀ (x : Fin p → ℕ) k, Function.extend inp x const (Sum.inl k) = x k := fun x k =>
    inp.injective.extend_apply x const k
  have hno : ∀ (x : Fin p → ℕ) b, Function.extend inp x const (Sum.inr b) = if b then C else c :=
    fun x b => Function.extend_apply' x const (Sum.inr b) (by simp [inp])
  obtain ⟨P, hP, hcomp⟩ := single_rule d inp const (out := Sum.inr false) (by simp [d]; omega)
  refine ⟨P, hP, hcomp f (fun _ => C) S m (fun k _ => hm k) (fun x n => ?_) fun x => ?_⟩
  · simp only [Sum.forall, hin, hno, Bool.forall_bool, d, Sum.elim_inl, Sum.elim_inr, mul_one,
      ite_true, Nat.cast_le, Bool.false_eq_true, ite_false]
    constructor
    · rintro ⟨h1, -, h2⟩
      exact ⟨h2, fun k hk => by simpa [hk] using h1 k⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun k => ?_, ?_, h1⟩
      · by_cases hk : k ∈ S
        · simpa [hk] using h2 k hk
        · simp [hk]
      · rw [mul_comm]
        exact (Nat.mul_le_mul_left _ h1).trans hC
  · rw [hf x, hno]
    simp [d]

private theorem floorSum_computed {f : (Fin p → ℕ) → ℕ} (h : IsFloorSum f) :
    ∃ P : Program p, P.Commuting ∧ P.Computes f := by
  classical
  obtain ⟨n, S, b, m, C, g, hSne, hSd, hb, hm, hg, hf⟩ := h
  -- registers: the inputs, a cap register for each `j`, and two registers for the constant
  obtain ⟨out, c, hout, hoS, hgo⟩ : ∃ (out : Fin p ⊕ (Fin n ⊕ Bool)) (c : ℕ),
      out ≠ Sum.inr (Sum.inr true) ∧
      (∀ j, (∀ k ∈ S j, out ≠ Sum.inl k) ∧ ∀ j', out ≠ Sum.inr (Sum.inl j')) ∧
      ∀ x, g x = c + (Sum.elim x (fun _ => 0) out : ℕ) := by
    rcases hg with ⟨c, hc⟩ | ⟨o, c, ho, hc⟩
    · exact ⟨Sum.inr (Sum.inr false), c, by simp, fun j => by simp, fun x => by simp [hc]⟩
    · refine ⟨Sum.inl o, c, by simp, fun j => ⟨fun k hk h => ?_, by simp⟩, fun x => ?_⟩
      · exact ho j (Sum.inl_injective h ▸ hk)
      · simp [hc, add_comm]
  let dj : Fin n → Fin p ⊕ (Fin n ⊕ Bool) → ℕ := fun j => Sum.elim
    (fun k => if k ∈ S j then m k else 0)
    (Sum.elim (fun j' => if j' = j then (if C j = ⊤ then 0 else 1) else 0) fun _ => 0)
  let dc : Fin p ⊕ (Fin n ⊕ Bool) → ℕ :=
    Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) fun b => if b then 1 else 0)
  let rule : Option (Fin n) → Rule (Fin p ⊕ (Fin n ⊕ Bool)) := fun j =>
    j.elim ⟨Finsupp.single out 1, ofFun dc⟩ fun j => ⟨Finsupp.single out (b j), ofFun (dj j)⟩
  let inp : Fin p ↪ Fin p ⊕ (Fin n ⊕ Bool) := ⟨Sum.inl, Sum.inl_injective⟩
  let const : Fin p ⊕ (Fin n ⊕ Bool) → ℕ := Sum.elim (fun _ => 0)
    (Sum.elim (fun j => (C j).toNat) fun b => if b then c else 0)
  let P : Program p := ⟨Fin p ⊕ (Fin n ⊕ Bool), Option (Fin n), inferInstance, inferInstance,
    rule, inp, const, out⟩
  have hdj : ∀ j i, (rule (some j)).d i = dj j i := fun _ _ => rfl
  have hdc : ∀ i, (rule none).d i = dc i := fun _ => rfl
  have haj : ∀ j i, (rule (some j)).a i = if out = i then b j else 0 := fun j i =>
    Finsupp.single_apply
  have hac : ∀ i, (rule none).a i = if out = i then 1 else 0 := fun i => Finsupp.single_apply
  have hdo : ∀ j, (rule j).d out = 0 := by
    intro j
    rcases j with _ | j
    · rw [hdc]
      rcases hr : out with k | j' | β
      · rfl
      · rfl
      · cases β
        · rfl
        · exact absurd hr hout
    · rw [hdj]
      rcases hr : out with k | j' | β
      · have hk : k ∉ S j := fun hk => (hoS j).1 k hk hr
        simp [dj, hk]
      · exact absurd hr ((hoS j).2 j')
      · rfl
  have hd : ∀ j, (rule j).d ≠ 0 := by
    intro j h0
    rcases j with _ | j
    · have h1 := DFunLike.congr_fun h0 (Sum.inr (Sum.inr true))
      rw [hdc] at h1
      simp [dc] at h1
    · obtain ⟨k, hk⟩ := hSne j
      have h1 := DFunLike.congr_fun h0 (Sum.inl k)
      rw [hdj] at h1
      have := hm k
      simp [dj, hk] at h1
      omega
  have hSep : Separated rule := by
    constructor
    · intro j t hjt i
      rcases j with _ | j <;> rcases t with _ | t
      · exact absurd rfl hjt
      · rcases i with k | j' | β
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rcases i with k | j' | β
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
      · have hne : j ≠ t := fun h => hjt (h ▸ rfl)
        rw [hdj, hdj]
        rcases i with k | j' | β
        · by_cases hk : k ∈ S j
          · right
            have : k ∉ S t := Finset.disjoint_left.1 (hSd hne) hk
            simp [dj, this]
          · left; simp [dj, hk]
        · by_cases hj' : j' = j
          · right
            have : j' ≠ t := fun h => hne (hj' ▸ h)
            simp [dj, this]
          · left; simp [dj, hj']
        · exact Or.inl rfl
    · intro j t i
      by_cases hi : out = i
      · left; rw [← hi]; exact hdo j
      · right
        rcases t with _ | t
        · rw [hac, ite_eq_right hi]
        · rw [haj, ite_eq_right hi]
  have hred : ∀ j, (rule j).Reduced := fun j i => by
    rcases hSep.2 j j i with h | h <;> simp [h]
  have hP : P.Commuting := ⟨hred, hd, fun j t h => by_contra fun hne =>
    hd j ((separated_iff.1 hSep).2.2 j t hne h), (separated_iff.1 hSep).2.1⟩
  have hin : ∀ (x : Fin p → ℕ) k, P.start x (Sum.inl k) = x k := start_input P
  have hcs : ∀ (x : Fin p → ℕ) i, P.start x (Sum.inr i) = const (Sum.inr i) := fun x i =>
    start_const P x (by rintro ⟨k, hk⟩; exact Sum.inl_ne_inr hk)
  refine ⟨P, hP, (computes_iff hP f).2 fun x => ?_⟩
  have hqc : firingCount (rule none) (P.start x) = c := by
    refine eq_of_forall_le_iff fun n => ?_
    rw [le_firingCount (hd none)]
    constructor
    · intro h
      have h1 := h (Sum.inr (Sum.inr true))
      rw [hcs, hdc] at h1
      simpa [dc, const] using h1
    · intro h i
      rw [hdc]
      rcases i with k | j' | _ | _
      · simp [dc]
      · simp [dc]
      · simp [dc]
      · rw [hcs]
        simpa [dc, const] using h
  have hqj : ∀ j, firingCount (rule (some j)) (P.start x) = floorMin (C j) (S j) m x := by
    intro j
    refine firingCount_eq_floorMin (hd _) (fun k _ => hm k) fun n => ?_
    rw [← cap_iff (C j) n]
    constructor
    · intro h
      refine ⟨?_, fun k hk => ?_⟩
      · have h1 := h (Sum.inr (Sum.inl j))
        rw [hcs, hdj] at h1
        simpa [dj, const] using h1
      · have h1 := h (Sum.inl k)
        rw [hin, hdj] at h1
        simpa [dj, hk] using h1
    · rintro ⟨h1, h2⟩ i
      rw [hdj]
      rcases i with k | j' | β
      · rw [hin]
        by_cases hk : k ∈ S j
        · simpa [dj, hk] using h2 k hk
        · simp [dj, hk]
      · rw [hcs]
        by_cases hj' : j' = j
        · subst hj'
          simpa [dj, const] using h1
        · simp [dj, hj']
      · simp [dj]
  have hso : P.start x out = Sum.elim x (fun _ => 0) out := by
    rcases hr : out with k | j' | β
    · rw [hin]; rfl
    · rw [hr] at hoS
      by_cases hn : Nonempty (Fin n)
      · exact absurd rfl ((hoS hn.some).2 j')
      · exact absurd ⟨j'⟩ hn
    · rw [hcs]
      cases β
      · rfl
      · exact absurd hr hout
  change (f x : ℤ) = finalState rule (P.start x) out
  rw [finalState, finsum_eq_sum_of_fintype, Fintype.sum_option, hqc, disp, hac, hdo, hso, hf x,
    hgo x]
  have hs : ∀ j, (firingCount (rule (some j)) (P.start x) : ℤ) *
      (rule (some j)).disp out = b j * floorMin (C j) (S j) m x := by
    intro j
    rw [hqj, disp, haj, hdo, ite_eq_left rfl]
    push_cast; ring
  rw [Finset.sum_congr rfl fun j _ => hs j, ite_eq_left rfl]
  push_cast; ring

private theorem floorMin_le {C : ℕ∞} {S : Finset (Fin p)} {m x : Fin p → ℕ} {i : Fin p}
    (hi : i ∈ S) : floorMin C S m x ≤ x i := by
  refine ENat.toNat_le_of_le_natCast ((min_le_right _ _).trans ((Finset.inf_le hi).trans ?_))
  exact Nat.cast_le.2 (Nat.div_le_self _ _)

/-- A function `ℕ^p → ℕ` is computed by a commuting program iff it is a sum of capped minima of
quotients over disjoint sets of inputs, plus a constant and at most one further input
(`IsFloorSum`), or an input minus a multiple of one such minimum (`IsInputRemainder`), or a constant
minus a multiple of one such minimum (`IsConstantRemainder`). Every such function is bounded by
`c + B (x_1 + ⋯ + x_p)` for some constants `c` and `B`. -/
theorem computed_by_commuting_iff (f : (Fin p → ℕ) → ℕ) :
    ((∃ P : Program p, P.Commuting ∧ P.Computes f) ↔
      IsFloorSum f ∨ IsInputRemainder f ∨ IsConstantRemainder f) ∧
    ((∃ P : Program p, P.Commuting ∧ P.Computes f) →
      ∃ c B : ℕ, ∀ x, f x ≤ c + B * ∑ i, x i) := by
  refine ⟨⟨fun ⟨P, hP, hf⟩ => forms_of_computes hP hf, ?_⟩, fun ⟨P, hP, hf⟩ => ?_⟩
  · rintro (h | h | h)
    · exact floorSum_computed h
    · exact inputRemainder_computed h
    · exact constantRemainder_computed h
  · have hle : ∀ (x : Fin p → ℕ) i, x i ≤ ∑ i, x i := fun x i =>
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rcases forms_of_computes hP hf with h | h | h
    · obtain ⟨n, S, b, m, C, g, hSne, -, -, -, hg, hf⟩ := h
      have hg' : ∃ c, ∀ x, g x ≤ c + ∑ i, x i := by
        rcases hg with ⟨c, hc⟩ | ⟨o, c, -, hc⟩
        · exact ⟨c, fun x => by rw [hc]; omega⟩
        · exact ⟨c, fun x => by rw [hc]; have := hle x o; omega⟩
      obtain ⟨c, hc⟩ := hg'
      refine ⟨c, 1 + ∑ j, b j, fun x => ?_⟩
      rw [hf x, add_mul, one_mul, ← add_assoc, Finset.sum_mul]
      refine Nat.add_le_add (hc x) (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_)
      obtain ⟨k, hk⟩ := hSne j
      exact (floorMin_le hk).trans (hle x k)
    · obtain ⟨o, m₀, C, S, m, -, -, -, hf⟩ := h
      refine ⟨0, 1, fun x => ?_⟩
      have h1 := hf x
      have h2 : (0 : ℤ) ≤ m₀ * floorMin (min ((x o / m₀ : ℕ) : ℕ∞) C) S m x := by positivity
      have h3 := hle x o
      omega
    · obtain ⟨c, m₀, C, S, m, -, -, -, hf⟩ := h
      refine ⟨c, 0, fun x => ?_⟩
      have h1 := hf x
      have h2 : (0 : ℤ) ≤ m₀ * floorMin (C : ℕ∞) S m x := by positivity
      omega

end Functions

end D5.S0.Computability.GuardedRules.ComputedFunctions
