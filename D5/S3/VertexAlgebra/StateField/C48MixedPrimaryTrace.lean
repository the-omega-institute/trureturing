/- GID: D5/S3/VertexAlgebra/StateField/C48MixedPrimaryTrace
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The c=48 two-zero-mode trace coefficients and the primary trace contraction. -/

import D5.S3.VertexAlgebra.StateField.C48Character
import D5.S3.VertexAlgebra.StateField.C48MixedPrimarySpectrum
import D5.S3.VertexAlgebra.StateField.C48PrimaryGradeThree
import D5.S3.VertexAlgebra.StateField.C48VacuumWordTrace

/-! Ordinary grade-three traces and the c=48 Jacobi rank from vacuum trace design. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48MixedPrimaryTrace

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open C48LowerPairTrace (LowerGrades OddPrimaryModes weightThree_lower_traces
  weightFive_lower_traces mixed_lower_traces)
open BorcherdsPermutations (modesOfStateField)
open LinearMap (BilinForm)
open scoped BigOperators

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {F : StateFieldVertexAlgebra V} (G : Grading F)

local notation "μ" => modesOfStateField F.stateField

/-- The ordinary grade-three one-point coefficient of the iterate state a_(i-1)b. -/
def onePoint {h k : ℤ} {a b : V} (ha : a ∈ G.grade h) (hb : b ∈ G.grade k)
    (i : ℕ) : ℂ :=
  LinearMap.trace ℂ (G.grade 3) (G.iterateBlock ha hb i 3)

section FullGradeTrace

variable [FiniteDimensional ℂ (G.grade 3)]

private theorem trace_reduction {h : ℕ} {k : ℤ} {a b ω : V} {form : BilinForm ℂ V}
    (hh : 0 < h) (ha : a ∈ G.grade h) (hb : b ∈ G.grade k)
    (h₁ : G.grade 1 = ⊥) (grades : LowerGrades G ω form) :
    LinearMap.trace ℂ (G.grade 3) (G.modeProduct ha hb 3 3) =
      (∑ i ∈ Finset.range h, ((h - 1).choose i : ℂ) * onePoint G ha hb i) -
      lowerPairTrace G ha hb 2 - lowerPairTrace G ha hb 0 := by
  have : FiniteDimensional ℂ (G.grade 0) :=
    grades.vacuum_span ▸ FiniteDimensional.span_singleton ℂ F.vacuum
  have : FiniteDimensional ℂ (G.grade 2) :=
    grades.conformal_span ▸ FiniteDimensional.span_singleton ℂ ω
  exact G.two_zero_mode_trace_grade_three hh ha hb h₁

/-- The three ordinary one-point inputs for two weight-three primaries give the
full grade-three coefficient, with the grade-two and vacuum traces included. -/
theorem trace_weightThree_pair {a b : V} (ha : a ∈ G.grade 3) (hb : b ∈ G.grade 3)
    (h₁ : G.grade 1 = ⊥) {ω : V} {form : BilinForm ℂ V}
    (grades : LowerGrades G ω form)
    (aModes : OddPrimaryModes F ω form 3 a) (bModes : OddPrimaryModes F ω form 3 b)
    (z₀ : onePoint G ha hb 0 = (-83044419 / 4 : ℂ) * form a b)
    (z₁ : onePoint G ha hb 1 = 19196720 * form a b)
    (z₂ : onePoint G ha hb 2 = -17658520 * form a b) :
    LinearMap.trace ℂ (G.grade 3) (G.modeProduct ha hb 3 3) = -26182 * form a b := by
  obtain ⟨t₂, t₀⟩ := weightThree_lower_traces grades ha hb aModes bModes
  rw [trace_reduction G (h := 3) (by decide) ha hb h₁ grades, t₂, t₀]
  norm_num [Finset.sum_range_succ, Nat.choose, z₀, z₁, z₂]
  ring

/-- The five ordinary one-point inputs for two weight-five primaries give the
grade-three coefficient when the lower-grade contributions vanish. -/
theorem trace_weightFive_pair {a b : V} (ha : a ∈ G.grade 5) (hb : b ∈ G.grade 5)
    (h₁ : G.grade 1 = ⊥) {ω : V} {form : BilinForm ℂ V}
    (grades : LowerGrades G ω form)
    (aModes : OddPrimaryModes F ω form 5 a) (bModes : OddPrimaryModes F ω form 5 b)
    (pairing : ℂ)
    (z₀ : onePoint G ha hb 0 = (-453849967 / 6 : ℂ) * pairing)
    (z₁ : onePoint G ha hb 1 = 67135600 * pairing)
    (z₂ : onePoint G ha hb 2 = (-473517825 / 8 : ℂ) * pairing)
    (z₃ : onePoint G ha hb 3 = (621461275 / 12 : ℂ) * pairing)
    (z₄ : onePoint G ha hb 4 = (-538994525 / 12 : ℂ) * pairing) :
    LinearMap.trace ℂ (G.grade 3) (G.modeProduct ha hb 3 3) = -82 * pairing := by
  obtain ⟨t₂, t₀⟩ := weightFive_lower_traces grades ha hb aModes bModes
  rw [trace_reduction G (h := 5) (by decide) ha hb h₁ grades, t₂, t₀]
  norm_num [Finset.sum_range_succ, Nat.choose, z₀, z₁, z₂, z₃, z₄]
  ring

/-- Vanishing mixed one-point coefficients give zero mixed trace. -/
theorem trace_mixed_pair {a b : V} (ha : a ∈ G.grade 3) (hb : b ∈ G.grade 5)
    (h₁ : G.grade 1 = ⊥) {ω : V} {form : BilinForm ℂ V}
    (grades : LowerGrades G ω form)
    (aModes : OddPrimaryModes F ω form 3 a) (bModes : OddPrimaryModes F ω form 5 b)
    (z : ∀ i < 3, onePoint G ha hb i = 0) :
    LinearMap.trace ℂ (G.grade 3) (G.modeProduct ha hb 3 3) = 0 := by
  obtain ⟨t₂, t₀⟩ := mixed_lower_traces grades ha hb aModes bModes
  rw [trace_reduction G (h := 3) (by decide) ha hb h₁ grades, t₂, t₀]
  simp [z 0 (by decide), z 1 (by decide), z 2 (by decide), Finset.sum_range_succ]

end FullGradeTrace

section Primary

open C48MixedPrimaryOPE (LocalOPE ModePairings WardContractions W W_pairing W_wedge_apply
  wedge wedge_ext exteriorAdjoint exteriorAdjoint_pairing mode_factorizations jacobi_full_rank_c48)

variable {P U R : Type*} [AddCommGroup P] [Module ℂ P] [FiniteDimensional ℂ P]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup R] [Module ℂ R]
  {s : BilinForm ℂ P} {B : (⋀[ℂ]^2 P) →ₗ[ℂ] P} {D : (⋀[ℂ]^2 P) →ₗ[ℂ] R}
variable (ope : LocalOPE (Q := U) F s B D)

local notation "vacuumLine" => μ (-2) ope.conformal F.vacuum

/-- The two diagonal blocks determine the trace on the primary and vacuum coordinates. -/
theorem trace_prod_diagonal (T : Module.End ℂ (P × ℂ)) :
    LinearMap.trace ℂ (P × ℂ) T =
      LinearMap.trace ℂ P ((LinearMap.fst ℂ P ℂ).comp (T.comp (LinearMap.inl ℂ P ℂ))) +
      LinearMap.trace ℂ ℂ ((LinearMap.snd ℂ P ℂ).comp (T.comp (LinearMap.inr ℂ P ℂ))) := by
  have split : (LinearMap.inl ℂ P ℂ).comp (LinearMap.fst ℂ P ℂ) +
      (LinearMap.inr ℂ P ℂ).comp (LinearMap.snd ℂ P ℂ) = LinearMap.id := by
    ext x <;> simp
  conv_lhs => rw [← T.comp_id, ← split]
  simp only [LinearMap.comp_add, map_add, ← LinearMap.comp_assoc]
  rw [LinearMap.trace_comp_comm' (LinearMap.fst ℂ P ℂ) (T.comp (LinearMap.inl ℂ P ℂ)),
    LinearMap.trace_comp_comm' (LinearMap.snd ℂ P ℂ) (T.comp (LinearMap.inr ℂ P ℂ))]
  simp only [LinearMap.comp_assoc]

omit [FiniteDimensional ℂ P] in
private theorem weightThree_block (c : P) (hc : ope.iP c ∈ G.grade 3)
    (e : (P × ℂ) ≃ₗ[ℂ] G.grade 3)
    (coords : ∀ x : P × ℂ, (e x : V) = ope.iP x.1 + x.2 • vacuumLine) (x : P × ℂ) :
    e.symm (G.modeBlock hc 3 3 (e x)) =
      (ope.primaryAction c x.1 + (6 * x.2) • c, -s c x.1 / 16) := by
  apply e.injective
  rw [e.apply_symm_apply]
  apply Subtype.ext
  change μ 2 (ope.iP c) (e x) =
    (e (ope.primaryAction c x.1 + (6 * x.2) • c, -s c x.1 / 16) : V)
  rw [coords, coords, map_add, map_smul, ope.ope_two, ope.mode_vacuum_descendant,
    ope.primaryAction_apply, map_add, map_smul]
  simp only [smul_smul, neg_div, neg_smul]
  rw [mul_comm x.2 (6 : ℂ)]
  abel

/-- The grade-three vacuum line contributes two rank-one terms to a pair of
weight-three modes. The off-diagonal blocks follow from the local OPE. -/
theorem projected_weightThree_correction (a b : P)
    (ha : ope.iP a ∈ G.grade 3) (hb : ope.iP b ∈ G.grade 3)
    (e : (P × ℂ) ≃ₗ[ℂ] G.grade 3) (hs : s.IsSymm)
    (coords : ∀ x : P × ℂ, (e x : V) = ope.iP x.1 + x.2 • vacuumLine) :
    LinearMap.trace ℂ P ((ope.primaryAction a).comp (ope.primaryAction b)) =
      LinearMap.trace ℂ (G.grade 3) (G.modeProduct ha hb 3 3) + (3 / 4 : ℂ) * s a b := by
  let T := e.symm.conj (G.modeProduct ha hb 3 3)
  have eval (x : P × ℂ) :
      T x = (ope.primaryAction a (ope.primaryAction b x.1 + (6 * x.2) • b) +
          (6 * (-s b x.1 / 16)) • a,
        -s a (ope.primaryAction b x.1 + (6 * x.2) • b) / 16) := by
    change e.symm (G.modeBlock ha 3 3 (G.modeBlock hb 3 3 (e x))) = _
    rw [← e.apply_symm_apply (G.modeBlock hb 3 3 (e x)), weightThree_block G ope a ha e coords,
      weightThree_block G ope b hb e coords]
  have pp : (LinearMap.fst ℂ P ℂ).comp (T.comp (LinearMap.inl ℂ P ℂ)) =
      (ope.primaryAction a).comp (ope.primaryAction b) -
        (3 / 8 : ℂ) • (s b).smulRight a := by
    apply LinearMap.ext
    intro x
    change (T (x, 0)).1 = ope.primaryAction a (ope.primaryAction b x) -
      (3 / 8 : ℂ) • (s b x • a)
    rw [eval]
    simp only [mul_zero, zero_smul, add_zero]
    have h : (6 : ℂ) * (-s b x / 16) = -((3 / 8 : ℂ) * s b x) := by ring
    rw [h, neg_smul, smul_smul, sub_eq_add_neg]
  have vv : (LinearMap.snd ℂ P ℂ).comp (T.comp (LinearMap.inr ℂ P ℂ)) =
      (-(3 / 8 : ℂ) * s a b) • LinearMap.id := by
    apply LinearMap.ext
    intro z
    change (T (0, z)).2 = (-(3 / 8 : ℂ) * s a b) * z
    rw [eval]
    simp only [map_zero, zero_add, map_smul, smul_eq_mul]
    ring
  have htrace := trace_prod_diagonal T
  rw [pp, vv, map_sub, map_smul, map_smul, LinearMap.trace_smulRight, LinearMap.trace_id,
    smul_eq_mul, smul_eq_mul, Module.finrank_self, Nat.cast_one, mul_one, hs.eq b a] at htrace
  rw [show LinearMap.trace ℂ (P × ℂ) T =
    LinearMap.trace ℂ (G.grade 3) (G.modeProduct ha hb 3 3) from
    LinearMap.trace_conj' _ e.symm] at htrace
  linear_combination -htrace

/-- The grade-three trace agrees with its primary compression for weight-five
modes that annihilate the vacuum line and preserve the primary summand. -/
theorem projected_weightFive_trace (a b : R)
    (ha : ope.iR a ∈ G.grade 5) (hb : ope.iR b ∈ G.grade 5)
    (e : (P × ℂ) ≃ₗ[ℂ] G.grade 3)
    (blockA : ∀ x : P × ℂ, e.symm (G.modeBlock ha 3 3 (e x)) =
      (ope.weightFiveAction a x.1, 0))
    (blockB : ∀ x : P × ℂ, e.symm (G.modeBlock hb 3 3 (e x)) =
      (ope.weightFiveAction b x.1, 0)) :
    LinearMap.trace ℂ P ((ope.weightFiveAction a).comp (ope.weightFiveAction b)) =
      LinearMap.trace ℂ (G.grade 3) (G.modeProduct ha hb 3 3) := by
  have diagonal : e.symm.conj (G.modeProduct ha hb 3 3) =
      LinearMap.prodMap ((ope.weightFiveAction a).comp (ope.weightFiveAction b)) 0 := by
    apply LinearMap.ext
    intro x
    change e.symm (G.modeBlock ha 3 3 (G.modeBlock hb 3 3 (e x))) =
      (ope.weightFiveAction a (ope.weightFiveAction b x.1), 0)
    rw [← e.apply_symm_apply (G.modeBlock hb 3 3 (e x)), blockA, blockB]
  rw [← LinearMap.trace_conj' (G.modeProduct ha hb 3 3) e.symm, diagonal,
    LinearMap.trace_prodMap', map_zero, add_zero]

/-- For a mixed pair the weight-five mode has zero vacuum block, so the
trace of the product is exactly the trace of the primary compression. -/
theorem projected_mixed_trace (a : P) (b : R)
    (ha : ope.iP a ∈ G.grade 3) (hb : ope.iR b ∈ G.grade 5)
    (e : (P × ℂ) ≃ₗ[ℂ] G.grade 3)
    (coords : ∀ x : P × ℂ, (e x : V) = ope.iP x.1 + x.2 • vacuumLine)
    (blockB : ∀ x : P × ℂ, e.symm (G.modeBlock hb 3 3 (e x)) =
      (ope.weightFiveAction b x.1, 0)) :
    LinearMap.trace ℂ P ((ope.primaryAction a).comp (ope.weightFiveAction b)) =
      LinearMap.trace ℂ (G.grade 3) (G.modeProduct ha hb 3 3) := by
  let T := e.symm.conj (G.modeProduct ha hb 3 3)
  have eval (x : P × ℂ) :
      T x = (ope.primaryAction a (ope.weightFiveAction b x.1),
        -s a (ope.weightFiveAction b x.1) / 16) := by
    change e.symm (G.modeBlock ha 3 3 (G.modeBlock hb 3 3 (e x))) = _
    rw [← e.apply_symm_apply (G.modeBlock hb 3 3 (e x)),
      weightThree_block G ope a ha e coords, blockB]
    simp
  have pp : (LinearMap.fst ℂ P ℂ).comp (T.comp (LinearMap.inl ℂ P ℂ)) =
      (ope.primaryAction a).comp (ope.weightFiveAction b) := by
    ext x
    change (T (x, 0)).1 = _
    rw [eval]
    rfl
  have vv : (LinearMap.snd ℂ P ℂ).comp (T.comp (LinearMap.inr ℂ P ℂ)) = 0 := by
    apply LinearMap.ext
    intro z
    change (T (0, z)).2 = 0
    rw [eval]
    simp
  rw [← LinearMap.trace_conj' (G.modeProduct ha hb 3 3) e.symm]
  change _ = LinearMap.trace ℂ (P × ℂ) T
  rw [trace_prod_diagonal, pp, vv, map_zero, add_zero]

/-- The trace form of W is minus twice the determinant pairing. -/
theorem trace_W_comp_W (hs : s.IsSymm) (u v : ⋀[ℂ]^2 P) :
    LinearMap.trace ℂ P ((W s u).comp (W s v)) = -2 * s.exteriorPower 2 v u := by
  have trace_wedge :
      (LinearMap.trace ℂ P).comp
        (((LinearMap.llcomp ℂ P P P).flip (W s v)).comp (W s)) =
      (-2 : ℂ) • s.exteriorPower 2 v := by
    apply wedge_ext
    intro a b
    let A := W s v
    have hw : W s (wedge a b) = (s b).smulRight a - (s a).smulRight b := by
      ext z
      simp [W_wedge_apply]
    have compose (f : P →ₗ[ℂ] ℂ) (x : P) :
        (f.smulRight x).comp A = (f.comp A).smulRight x := rfl
    change LinearMap.trace ℂ P ((W s (wedge a b)).comp A) =
      -2 * s.exteriorPower 2 v (wedge a b)
    rw [hw, LinearMap.sub_comp, map_sub, compose, compose, LinearMap.trace_smulRight,
      LinearMap.trace_smulRight]
    change s b (A a) - s a (A b) = _
    rw [hs.eq b (A a), hs.eq a (A b)]
    change s (W s v a) b - s (W s v b) a = _
    rw [W_pairing, W_pairing, LocalOPE.wedge_swap a b, map_neg]
    ring
  exact LinearMap.congr_fun trace_wedge u

section PrimaryDerivations

open C48MixedPrimaryOPE (commutator_wedge mixedOperator mixed_eigenspaces operator_factorizations)

local notation "E" => (⋀[ℂ]^2 P)
local notation "τ" => (104725 / 8 : ℂ)

private theorem primary_multiplication_trace (hn : s.Nondegenerate) (hs : s.IsSymm)
    {t : BilinForm ℂ R} (hp : ModePairings ope t) (w : WardContractions B D hn t)
    (a b : P) :
    LinearMap.trace ℂ P ((ope.primaryAction a).comp (ope.primaryAction b)) =
      (-2 : ℂ) * τ * s a b := by
  have hB : B (exteriorAdjoint hn s B a) = τ • a := LinearMap.congr_fun w.bracket a
  rw [(mode_factorizations ope hn t hp).1]
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.neg_comp,
    LinearMap.comp_neg, neg_neg, trace_W_comp_W hs, exteriorAdjoint_pairing, hB,
    map_smul, smul_eq_mul, hs.eq b a]
  ring

/-- Every complex-linear derivation of the alternating weight-three primary product
vanishes under the local mixed OPE, mode pairings, and Ward contractions.
The product is `B (wedge a b)`, identified by `LocalOPE.primaryAction_apply`
with the projection of the mode of index two in `LocalOPE.ope_two`. -/
theorem primary_derivation_eq_zero (hn : s.Nondegenerate) (hs : s.IsSymm)
    {t : BilinForm ℂ R} (hp : ModePairings ope t) (w : WardContractions B D hn t)
    (T : Module.End ℂ P)
    (hT : ∀ a b : P, T (B (wedge a b)) = B (wedge (T a) b) + B (wedge a (T b))) :
    T = 0 := by
  let A := ope.primaryAction
  let tr := LinearMap.trace ℂ P
  let M := mixedOperator hn t B D
  let Φ := -W s
  have trace_pair (a b : P) : tr (A a * A b) = (-2 : ℂ) * τ * s a b :=
    primary_multiplication_trace ope hn hs hp w a b
  have derivation (a : P) : T * A a - A a * T = A (T a) := by
    apply LinearMap.ext
    intro b
    -- Projecting ope_two keeps the primary term and kills the vacuum descendant.
    simp only [LinearMap.sub_apply, Module.End.mul_apply, A, ope.primaryAction_apply]
    rw [hT a b, add_sub_cancel_right]
  have trace_comm (X Y : Module.End ℂ P) : tr (X * Y) = tr (Y * X) :=
    LinearMap.trace_comp_comm' Y X
  have skew (a b : P) : s (T a) b + s a (T b) = 0 := by
    have hprod : A (T a) * A b + A a * A (T b) =
        T * (A a * A b) - (A a * A b) * T := by
      rw [← derivation a, ← derivation b, sub_mul, mul_sub,
        mul_assoc T (A a) (A b), mul_assoc (A a) T (A b), mul_assoc (A a) (A b) T]
      abel
    have h := congrArg tr hprod
    rw [map_add, trace_pair, trace_pair, map_sub, trace_comm T (A a * A b), sub_self] at h
    have hscaled : ((-2 : ℂ) * τ) * (s (T a) b + s a (T b)) = 0 := by
      rw [mul_add]
      exact h
    exact (mul_eq_zero.mp hscaled).resolve_left (by norm_num)
  -- Pair T with the endomorphism represented by each exterior vector.
  let f : E →ₗ[ℂ] ℂ := tr.comp ((LinearMap.llcomp ℂ P P P T).comp Φ)
  have phi_wedge (a b : P) : Φ (wedge a b) = (s a).smulRight b - (s b).smulRight a := by
    apply LinearMap.ext
    intro x
    change (-W s) (wedge a b) x = _
    simp only [LinearMap.neg_apply, LinearMap.sub_apply, W_wedge_apply,
      LinearMap.smulRight_apply, neg_sub]
  have rankOne (l : P →ₗ[ℂ] ℂ) (b : P) : T * l.smulRight b = l.smulRight (T b) := by
    apply LinearMap.ext
    intro x
    change T (l x • b) = l x • T b
    exact map_smul T (l x) b
  have f_wedge (a b : P) : f (wedge a b) = (-2 : ℂ) * s (T a) b := by
    change tr (T * Φ (wedge a b)) = _
    rw [phi_wedge, mul_sub, map_sub, rankOne, rankOne]
    change LinearMap.trace ℂ P ((s a).smulRight (T b)) -
      LinearMap.trace ℂ P ((s b).smulRight (T a)) = _
    rw [LinearMap.trace_smulRight, LinearMap.trace_smulRight, hs.eq b (T a)]
    linear_combination skew a b
  have mixed_wedge (a b : P) : Φ (M (wedge a b)) = A a * A b - A b * A a := by
    have h := LinearMap.congr_fun (operator_factorizations ope hn t hs hp).1 (wedge a b)
    rw [commutator_wedge] at h
    exact h.symm
  have f_mixed_wedge (a b : P) : f (M (wedge a b)) = (-2 : ℂ) * τ * s (T a) b := by
    change tr (T * Φ (M (wedge a b))) = _
    calc
      tr (T * Φ (M (wedge a b))) = tr ((T * A a - A a * T) * A b) := by
        rw [mixed_wedge, mul_sub, sub_mul, map_sub, map_sub, mul_assoc T (A a) (A b),
          ← mul_assoc T (A b) (A a), trace_comm (T * A b) (A a), mul_assoc (A a) T (A b)]
      _ = (-2 : ℂ) * τ * s (T a) b := by rw [derivation a, trace_pair]
  -- The spectrum makes the shifted operator surjective, so this pairing vanishes.
  let shift : Module.End ℂ E := M - τ • (1 : Module.End ℂ E)
  have f_shift : f.comp shift = 0 := by
    apply wedge_ext
    intro a b
    change f (M (wedge a b) - τ • wedge a b) = 0
    rw [map_sub, map_smul, smul_eq_mul, f_mixed_wedge, f_wedge]
    ring
  have hker : LinearMap.ker shift = ⊥ := by
    have heigen := (mixed_eigenspaces hs w).2.2.2 τ (by norm_num) (by norm_num) (by norm_num)
    rw [Module.End.eigenspace_def] at heigen
    exact heigen
  have hsurj : Function.Surjective shift :=
    LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker)
  have f_zero (u : E) : f u = 0 := by
    obtain ⟨v, rfl⟩ := hsurj u
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using LinearMap.congr_fun f_shift v
  -- Nondegeneracy recovers T from its pairings on decomposable wedges.
  apply LinearMap.ext
  intro a
  change T a = 0
  apply hn.1
  intro b
  have h := f_wedge a b
  rw [f_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)

end PrimaryDerivations

private theorem contraction_of_mode_trace {X Y : Type*}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (hn : s.Nondegenerate) (hs : s.IsSymm) (t : BilinForm ℂ Y) (ht : t.Nondegenerate)
    (f : (⋀[ℂ]^2 P) →ₗ[ℂ] Y) (q : X →ₗ[ℂ] (⋀[ℂ]^2 P)) (c : X →ₗ[ℂ] Y)
    (tracePair : ∀ x y,
      LinearMap.trace ℂ P ((-W s (q x)).comp (-W s (exteriorAdjoint hn t f y))) =
        -2 * t y (c x)) :
    f.comp q = c := by
  apply LinearMap.ext
  intro x
  apply eq_of_sub_eq_zero
  apply ht.flip.1
  intro y
  have h := tracePair x y
  rw [LinearMap.neg_comp, LinearMap.comp_neg, neg_neg, trace_W_comp_W hs,
    exteriorAdjoint_pairing] at h
  change t y (f (q x) - c x) = 0
  rw [map_sub]
  linear_combination -h / 2

/-- The compressed weight-five trace pairing determines DD*. -/
theorem weightFive_contraction_of_mode_trace (hn : s.Nondegenerate)
    (hs : s.IsSymm) (t : BilinForm ℂ R) (ht : t.Nondegenerate) (hp : ModePairings ope t)
    (tracePair : ∀ x y : R,
      LinearMap.trace ℂ P ((ope.weightFiveAction x).comp (ope.weightFiveAction y)) =
        -82 * t y x) :
    D.comp (exteriorAdjoint hn t D) = (41 : ℂ) • LinearMap.id := by
  have mode := (mode_factorizations ope hn t hp).2
  apply contraction_of_mode_trace hn hs t ht
  intro x y
  have h := tracePair x y
  rw [mode] at h
  simp only [LinearMap.comp_apply, LinearMap.neg_apply] at h
  rw [LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_eq_mul]
  linear_combination h

/-- The compressed weight-three trace pairing determines BB*. -/
theorem weightThree_contraction_of_mode_trace (hn : s.Nondegenerate)
    (hs : s.IsSymm) (t : BilinForm ℂ R) (hp : ModePairings ope t)
    (tracePair : ∀ x y : P,
      LinearMap.trace ℂ P ((ope.primaryAction x).comp (ope.primaryAction y)) =
        (-104725 / 4 : ℂ) * s y x) :
    B.comp (exteriorAdjoint hn s B) = (104725 / 8 : ℂ) • LinearMap.id := by
  have mode := (mode_factorizations ope hn t hp).1
  apply contraction_of_mode_trace hn hs s hn
  intro x y
  have h := tracePair x y
  rw [mode] at h
  simp only [LinearMap.comp_apply, LinearMap.neg_apply] at h
  rw [LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_eq_mul]
  linear_combination h

/-- The vanishing compressed mixed trace gives DB* = 0. -/
theorem mixed_contraction_of_mode_trace (hn : s.Nondegenerate)
    (hs : s.IsSymm) (t : BilinForm ℂ R) (ht : t.Nondegenerate) (hp : ModePairings ope t)
    (tracePair : ∀ x : P, ∀ y : R,
      LinearMap.trace ℂ P ((ope.primaryAction x).comp (ope.weightFiveAction y)) = 0) :
    D.comp (exteriorAdjoint hn s B) = 0 := by
  obtain ⟨modeB, modeD⟩ := mode_factorizations ope hn t hp
  apply contraction_of_mode_trace hn hs t ht
  intro x y
  have h := tracePair x y
  rw [modeB, modeD] at h
  simpa only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.zero_apply, map_zero,
    mul_zero] using h

/-- All three Ward contractions follow from the primary pair traces. -/
theorem ward_contractions_of_mode_traces (hn : s.Nondegenerate) (hs : s.IsSymm)
    (t : BilinForm ℂ R) (ht : t.Nondegenerate) (hp : ModePairings ope t)
    (traceThree : ∀ x y : P,
      LinearMap.trace ℂ P ((ope.primaryAction x).comp (ope.primaryAction y)) =
        (-104725 / 4 : ℂ) * s y x)
    (traceFive : ∀ x y : R,
      LinearMap.trace ℂ P ((ope.weightFiveAction x).comp (ope.weightFiveAction y)) =
        -82 * t y x)
    (traceMixed : ∀ x : P, ∀ y : R,
      LinearMap.trace ℂ P ((ope.primaryAction x).comp (ope.weightFiveAction y)) = 0) :
    WardContractions B D hn t :=
  ⟨weightThree_contraction_of_mode_trace ope hn hs t hp traceThree,
    weightFive_contraction_of_mode_trace ope hn hs t ht hp traceFive,
    mixed_contraction_of_mode_trace ope hn hs t ht hp traceMixed⟩

/-- The three compressed primary pair traces imply the exact c=48 Jacobi rank. -/
theorem jacobi_full_rank_c48_of_mode_traces (hn : s.Nondegenerate) (hs : s.IsSymm)
    (t : BilinForm ℂ R) (ht : t.Nondegenerate) (hp : ModePairings ope t)
    (traceThree : ∀ x y : P,
      LinearMap.trace ℂ P ((ope.primaryAction x).comp (ope.primaryAction y)) =
        (-104725 / 4 : ℂ) * s y x)
    (traceFive : ∀ x y : R,
      LinearMap.trace ℂ P ((ope.weightFiveAction x).comp (ope.weightFiveAction y)) =
        -82 * t y x)
    (traceMixed : ∀ x : P, ∀ y : R,
      LinearMap.trace ℂ P ((ope.primaryAction x).comp (ope.weightFiveAction y)) = 0)
    (hd : Module.finrank ℂ P = 42987519) :
    Module.finrank ℂ (LinearMap.range ope.jacobiDefect) = 923963373393921 :=
  jacobi_full_rank_c48 ope hs
    (ward_contractions_of_mode_traces ope hn hs t ht hp traceThree traceFive traceMixed) hp hd

omit [FiniteDimensional ℂ P] in
private theorem weightFive_block {form : BilinForm ℂ V} (hsym : form.IsSymm)
    (hn : s.Nondegenerate) (hs : s.IsSymm) (nonzero : ∃ a : P, a ≠ 0)
    (pairingThree : ∀ a b : P, form (ope.iP a) (ope.iP b) = s a b)
    (primaryThree : ∀ a, OddPrimaryModes F ope.conformal form 3 (ope.iP a))
    (r : R) (hr : ope.iR r ∈ G.grade 5)
    (rModes : OddPrimaryModes F ope.conformal form 5 (ope.iR r))
    (e : (P × ℂ) ≃ₗ[ℂ] G.grade 3)
    (coords : ∀ x : P × ℂ, (e x : V) = ope.iP x.1 + x.2 • vacuumLine)
    (x : P × ℂ) :
    e.symm (G.modeBlock hr 3 3 (e x)) = (ope.weightFiveAction r x.1, 0) := by
  have orthogonal (a : P) : form (ope.iP a) vacuumLine = 0 := by
    have adj := (primaryThree a).adjoint 2 vacuumLine vacuumLine
    rw [show (2 * 3 - 2 - 2 : ℤ) = 2 by decide, ope.mode_vacuum_descendant,
      form.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul, hsym.eq vacuumLine (ope.iP a)] at adj
    linear_combination adj / 12
  have norm : form vacuumLine vacuumLine = 96 := by
    obtain ⟨a, ha⟩ := nonzero
    have hpair : ∃ b : P, s a b ≠ 0 := by
      by_contra! h
      exact ha (hn.1 a h)
    obtain ⟨b, hab⟩ := hpair
    have adj := (primaryThree a).adjoint 2 (ope.iP b) vacuumLine
    rw [show (2 * 3 - 2 - 2 : ℤ) = 2 by decide, ope.mode_vacuum_descendant, ope.ope_two,
      form.map_sub₂, orthogonal, form.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul,
      pairingThree, hs.eq b a] at adj
    have hz : s a b * (form vacuumLine vacuumLine - 96) = 0 := by
      linear_combination -16 * adj
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hab)
  have kill : μ 4 (ope.iR r) vacuumLine = 0 := by
    have comm := rModes.commutator_vacuum (-3) 4
    have c₁ : μ 4 (ope.iR r) F.vacuum = 0 := F.creativity _ _ (by decide)
    have c₂ : μ 1 (ope.iR r) F.vacuum = 0 := F.creativity _ _ (by decide)
    rw [show (-3 : ℤ) + 1 = -2 by decide, show (-3 : ℤ) + 4 = 1 by decide,
      c₁, c₂, map_zero, smul_zero, zero_sub, neg_eq_zero] at comm
    exact comm
  let w := e.symm (G.modeBlock hr 3 3 (e x))
  have eval : (e w : V) = μ 4 (ope.iR r) (ope.iP x.1) := by
    change (e (e.symm (G.modeBlock hr 3 3 (e x))) : V) = _
    rw [e.apply_symm_apply]
    change μ 4 (ope.iR r) (e x : V) = _
    rw [coords, map_add, map_smul, kill, smul_zero, add_zero]
  have first : w.1 = ope.weightFiveAction r x.1 := by
    change w.1 = ope.π (μ 4 (ope.iR r) (ope.iP x.1))
    have h := congrArg ope.π ((coords w).symm.trans eval)
    simpa only [map_add, map_smul, ope.project_primary, ope.project_vacuum, smul_zero, add_zero]
      using h
  have second : w.2 = 0 := by
    have adj := rModes.adjoint 4 (ope.iP x.1) vacuumLine
    rw [show (2 * 5 - 2 - 4 : ℤ) = 4 by decide, kill, map_zero, neg_zero,
      ← eval, coords, form.map_add₂, orthogonal, form.map_smul₂, norm, zero_add,
      smul_eq_mul] at adj
    exact (mul_eq_zero.mp adj).resolve_right (by norm_num)
  exact Prod.ext first second

/-- The ordinary grade-three one-point coefficients imply the exact c=48 Jacobi
rank. The lower traces and the weight-five block follow from local mode identities. -/
theorem jacobi_full_rank_c48_of_one_point_traces (hn : s.Nondegenerate) (hs : s.IsSymm)
    (t : BilinForm ℂ R) (ht : t.Nondegenerate) (hp : ModePairings ope t)
    (hd : Module.finrank ℂ P = 42987519) (h₁ : G.grade 1 = ⊥)
    (hP : ∀ a, ope.iP a ∈ G.grade 3) (hR : ∀ r, ope.iR r ∈ G.grade 5)
    (e : (P × ℂ) ≃ₗ[ℂ] G.grade 3)
    (coords : ∀ x : P × ℂ, (e x : V) = ope.iP x.1 + x.2 • vacuumLine)
    {form : BilinForm ℂ V} (grades : LowerGrades G ope.conformal form)
    (pairingThree : ∀ a b : P, form (ope.iP a) (ope.iP b) = s a b)
    (primaryThree : ∀ a, OddPrimaryModes F ope.conformal form 3 (ope.iP a))
    (primaryFive : ∀ r, OddPrimaryModes F ope.conformal form 5 (ope.iR r))
    (zThree : ∀ a b : P,
      onePoint G (hP a) (hP b) 0 = (-83044419 / 4 : ℂ) * s a b ∧
      onePoint G (hP a) (hP b) 1 = 19196720 * s a b ∧
      onePoint G (hP a) (hP b) 2 = -17658520 * s a b)
    (zFive : ∀ a b : R,
      onePoint G (hR a) (hR b) 0 = (-453849967 / 6 : ℂ) * t b a ∧
      onePoint G (hR a) (hR b) 1 = 67135600 * t b a ∧
      onePoint G (hR a) (hR b) 2 = (-473517825 / 8 : ℂ) * t b a ∧
      onePoint G (hR a) (hR b) 3 = (621461275 / 12 : ℂ) * t b a ∧
      onePoint G (hR a) (hR b) 4 = (-538994525 / 12 : ℂ) * t b a)
    (zMixed : ∀ (a : P) (b : R) (i : ℕ), i < 3 → onePoint G (hP a) (hR b) i = 0) :
    Module.finrank ℂ (LinearMap.range ope.jacobiDefect) = 923963373393921 := by
  have : FiniteDimensional ℂ (G.grade 3) :=
    Module.Finite.of_surjective e.toLinearMap e.surjective
  have nonzero : ∃ a : P, a ≠ 0 :=
    Module.finrank_pos_iff_exists_ne_zero.mp (by rw [hd]; decide)
  have blockFive (r : R) :=
    weightFive_block G ope grades.symmetric hn hs nonzero pairingThree primaryThree
      r (hR r) (primaryFive r) e coords
  apply jacobi_full_rank_c48_of_mode_traces ope hn hs t ht hp _ _ _ hd
  · intro a b
    obtain ⟨z₀, z₁, z₂⟩ := zThree a b
    have traceThree := trace_weightThree_pair G (hP a) (hP b) h₁ grades
      (primaryThree a) (primaryThree b) (by rw [pairingThree]; exact z₀)
      (by rw [pairingThree]; exact z₁) (by rw [pairingThree]; exact z₂)
    rw [projected_weightThree_correction G ope a b (hP a) (hP b) e hs coords, traceThree,
      pairingThree, hs.eq b a]
    ring
  · intro a b
    obtain ⟨z₀, z₁, z₂, z₃, z₄⟩ := zFive a b
    rw [projected_weightFive_trace G ope a b (hR a) (hR b) e (blockFive a) (blockFive b),
      trace_weightFive_pair G (hR a) (hR b) h₁ grades (primaryFive a) (primaryFive b)
        (t b a) z₀ z₁ z₂ z₃ z₄]
  · intro a b
    rw [projected_mixed_trace G ope a b (hP a) (hR b) e coords (blockFive b),
      trace_mixed_pair G (hP a) (hR b) h₁ grades (primaryThree a) (primaryFive b) (zMixed a b)]

end Primary

section VacuumDesign

open C48VacuumWard
open StateFieldResidueReconstruction (integerBinomial epsilon)
open UpperHalfPlane
open scoped MatrixGroups

/-- The Höhn trace-design identity and the vacuum word spans at the weights
used by the grade-three Ward calculation. -/
structure VacuumTraceDesign (ω : V) where
  projection : V →ₗ[ℂ] V
  fix_vacuum : projection F.vacuum = F.vacuum
  map_grade : ∀ {d : ℤ} {v : V}, v ∈ G.grade d → projection v ∈ G.grade d
  commute_positive : ∀ r > (0 : ℤ), ∀ x, μ (r + 1) ω (projection x) = projection (μ (r + 1) ω x)
  trace_design : ∀ (block : Fin 7) {v : V} (hv : v ∈ G.grade (weight block)),
    LinearMap.trace ℂ (G.grade 3) (G.modeBlock hv 3 3) =
      LinearMap.trace ℂ (G.grade 3) (G.modeBlock (map_grade hv) 3 3)
  spanning_words : ∀ (block : Fin 7) {v : V}, v ∈ G.grade (weight block) →
    ∃ α : Fin (words block).length → ℂ,
      projection v = ∑ q, α q • vacuumWord F ω (word block q)

/-- Translation and the primary Virasoro identities give the mode commutator. -/
theorem primary_commutator {ω a : V} {h : ℤ}
    (translate : ∀ n : ℤ, ∀ v x : V, μ n (F.translation v) x = -(n : ℂ) • μ (n - 1) v x)
    (LminusOne : μ 0 ω a = F.translation a)
    (weight_eq : μ 1 ω a = (h : ℂ) • a)
    (highest : ∀ r > (0 : ℤ), μ (r + 1) ω a = 0)
    (m j : ℤ) (x : V) :
    μ (m + 1) ω (μ j a x) - μ j a (μ (m + 1) ω x) =
      (((m + 1) * (h - 1) - j : ℤ) : ℂ) • μ (m + j) a x := by
  classical
  have raw := (F.borcherds ω a x (m + 1) j 0).2.2.2
  change (∑ᶠ i : ℕ, integerBinomial (m + 1) i • μ (m + 1 + j - i) (μ (0 + i) ω a) x) =
    ∑ᶠ i : ℕ, ((-1 : ℂ) ^ i * integerBinomial 0 i) •
      (μ (m + 1 + 0 - i) ω (μ (j + i) a x) -
        epsilon 0 • μ (j + 0 - i) a (μ (m + 1 + i) ω x)) at raw
  let term (i : ℕ) := integerBinomial (m + 1) i • μ (m + 1 + j - i) (μ (0 + i) ω a) x
  have support : Function.support term ⊆ Finset.range 2 := by
    intro i hi
    by_contra hout
    have hi₂ : 2 ≤ i := Nat.le_of_not_gt (fun hp => hout (Finset.mem_range.mpr hp))
    have hz : μ (0 + (i : ℤ)) ω a = 0 := by
      simpa only [show (i : ℤ) - 1 + 1 = 0 + i by omega] using
        highest ((i : ℤ) - 1) (by omega)
    exact hi (by simp only [term, hz, map_zero, LinearMap.zero_apply, smul_zero])
  change (∑ᶠ i, term i) = _ at raw
  rw [finsum_eq_sum_of_support_subset _ support, finsum_eq_single _ 0] at raw
  · simp [term, Finset.sum_range_succ, integerBinomial, epsilon, LminusOne, weight_eq,
      translate, show m + 1 + j - 1 = m + j by omega] at raw
    rw [← raw]
    push_cast
    module
  · intro i hi
    simp [integerBinomial, Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hi)]

/-- Borcherds and translation covariance identify the modes of a translated state. -/
theorem translation_mode_of_conformal {ω : V} (translate : F.translation = μ 0 ω)
    (n : ℤ) (a x : V) : μ n (F.translation a) x = -(n : ℂ) • μ (n - 1) a x := by
  have raw := (F.borcherds ω a x 0 n 0).2.2.2
  change (∑ᶠ i : ℕ, integerBinomial 0 i • μ (0 + n - i) (μ (0 + i) ω a) x) =
    ∑ᶠ i : ℕ, ((-1 : ℂ) ^ i * integerBinomial 0 i) •
      (μ (0 + 0 - i) ω (μ (n + i) a x) -
        epsilon 0 • μ (n + 0 - i) a (μ (0 + i) ω x)) at raw
  rw [finsum_eq_single _ 0, finsum_eq_single _ 0] at raw
  · have cov := congrArg (fun t : Module.End ℂ V => t x) (F.covariance a n)
    change F.translation (μ n a x) - μ n a (F.translation x) =
      -(n : ℂ) • μ (n - 1) a x at cov
    simpa [integerBinomial, epsilon, ← translate, cov] using raw
  · intro i hi
    simp [integerBinomial, Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hi)]
  · intro i hi
    simp [integerBinomial, Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hi)]

/-- Moving `L₁` past an ordinary zero mode on `L₋₁ x` gives the
level-one Gram term, the double commutator, and a translation term. -/
theorem levelOne_zeroMode_commute {ω a x : V} {h p : ℤ}
    (vir : C48PrimaryGradeThree.VirasoroRelations F ω)
    (translate : F.translation = μ 0 ω)
    (weightA : μ 1 ω a = (h : ℂ) • a)
    (highestA : ∀ r > (0 : ℤ), μ (r + 1) ω a = 0)
    (weightX : μ 1 ω x = (p : ℂ) • x) (highestX : μ 2 ω x = 0) :
    μ 2 ω (μ (h - 1) a (μ 0 ω x)) =
      (2 * (p : ℂ) + (h : ℂ) * ((h : ℂ) - 1)) • μ (h - 1) a x +
        ((h : ℂ) - 1) • μ 0 ω (μ h a x) := by
  have gram : μ 2 ω (μ 0 ω x) = (2 * (p : ℂ)) • x := by
    simpa [central, highestX, weightX, smul_smul] using vir 1 (-1) x
  have comm := primary_commutator (translation_mode_of_conformal translate)
    (by rw [translate]) weightA highestA
  have up := comm 1 (h - 1) (μ 0 ω x)
  rw [show (1 + 1 : ℤ) = 2 by decide, show 1 + (h - 1) = h by omega,
    show (2 : ℤ) * (h - 1) - (h - 1) = h - 1 by omega] at up
  have down := comm (-1) h x
  rw [show (-1 + 1 : ℤ) = 0 by decide, show -1 + h = h - 1 by omega,
    zero_mul, zero_sub, Int.cast_neg] at down
  have moveDown : μ h a (μ 0 ω x) = μ 0 ω (μ h a x) + (h : ℂ) • μ (h - 1) a x := by
    have reversed : μ h a (μ 0 ω x) - μ 0 ω (μ h a x) = -((-(h : ℂ)) • μ (h - 1) a x) :=
      (neg_sub _ _).symm.trans (congrArg (fun y : V => -y) down)
    rw [neg_smul (h : ℂ) (μ (h - 1) a x), neg_neg] at reversed
    exact (sub_eq_iff_eq_add.mp reversed).trans (add_comm _ _)
  rw [(sub_eq_iff_eq_add.mp up), gram, moveDown, map_smul, Int.cast_sub, Int.cast_one]
  module

/-- Dividing the level-one zero-mode pairing by the Gram scalar `2p`
gives the compressed pairing on primaries of nonzero weight `p`. -/
theorem levelOne_zeroMode_normalized_pair {ω a x y : V} {h p : ℤ} (hp : p ≠ 0)
    (vir : C48PrimaryGradeThree.VirasoroRelations F ω) (translate : F.translation = μ 0 ω)
    {form : BilinForm ℂ V} (symmetric : form.IsSymm)
    (virAdj : ∀ v w, form (μ 0 ω v) w = form v (μ 2 ω w))
    (weightA : μ 1 ω a = (h : ℂ) • a)
    (highestA : ∀ r > (0 : ℤ), μ (r + 1) ω a = 0)
    (weightX : μ 1 ω x = (p : ℂ) • x) (highestX : μ 2 ω x = 0) (highestY : μ 2 ω y = 0) :
    form (μ (h - 1) a (μ 0 ω x)) (μ 0 ω y) / (2 * (p : ℂ)) =
      (1 + (h : ℂ) * ((h : ℂ) - 1) / (2 * (p : ℂ))) * form (μ (h - 1) a x) y := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  have leftAdj (v : V) : form v (μ 0 ω y) = form (μ 2 ω v) y :=
    (symmetric.eq v _).trans ((virAdj y v).trans (symmetric.eq y _))
  rw [leftAdj, levelOne_zeroMode_commute vir translate weightA highestA weightX highestX,
    form.map_add₂, form.map_smul₂, form.map_smul₂, virAdj, highestY, map_zero, smul_zero,
    add_zero, smul_eq_mul]
  field_simp [hp']

#print axioms levelOne_zeroMode_commute
#print axioms levelOne_zeroMode_normalized_pair

open C48MixedPrimaryOPE (LocalOPE ModePairings wedge)
open C48MixedPrimaryOPE.LocalOPE (wedge_swap)

variable {P U R : Type*} [AddCommGroup P] [Module ℂ P] [FiniteDimensional ℂ P]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup R] [Module ℂ R]
  {s : BilinForm ℂ P} {B : (⋀[ℂ]^2 P) →ₗ[ℂ] P} {D : (⋀[ℂ]^2 P) →ₗ[ℂ] R}
  (ope : LocalOPE (Q := U) F s B D)

/-- The ordinary trace-design identity on the Virasoro vacuum projection
implies full Jacobi rank at c=48 under the local conformal mode laws.
The primary range supplies the canonical coordinates, the character gives the
primary dimension, and the invariant form gives both projected mode pairings. -/
theorem jacobi_full_rank_c48_of_vacuum_trace_design
    (hn : s.Nondegenerate) (t : BilinForm ℂ R) (ht : t.Nondegenerate)
    (h₁ : G.grade 1 = ⊥)
    (hR : ∀ b, ope.iR b ∈ G.grade 5)
    {form : BilinForm ℂ V} (grades : LowerGrades G ope.conformal form)
    (primary_range : LinearMap.range ope.iP =
      (C48PrimaryGradeThree.primary G ope.conformal form).map (G.grade 3).subtype)
    (f : ModularForm 𝒮ℒ 24)
    (character : qExpansion 1 f =
      (qExpansion 1 ModularForm.discriminant).divXPowOrder ^ 2 * C48Character.gradeSeries G)
    (pairingThree : ∀ a b : P, form (ope.iP a) (ope.iP b) = s a b)
    (pairingFive : ∀ a b : R, form (ope.iR a) (ope.iR b) = t a b)
    (vir : C48PrimaryGradeThree.VirasoroRelations F ope.conformal)
    (translate : F.translation = μ 0 ope.conformal)
    (highestR : ∀ (b : R) (r : ℤ), 0 < r → μ (r + 1) ope.conformal (ope.iR b) = 0)
    (weightFive : ∀ b : R, μ 1 ope.conformal (ope.iR b) = (5 : ℂ) • ope.iR b)
    (virAdj : ∀ (r : ℤ) (x y : V),
      form (μ (1 - r) ope.conformal x) y = form x (μ (r + 1) ope.conformal y))
    (adjP : ∀ (a : P) (j : ℤ) (x y : V),
      form (μ j (ope.iP a) x) y = -form x (μ (2 * 3 - 2 - j) (ope.iP a) y))
    (adjR : ∀ (b : R) (j : ℤ) (x y : V),
      form (μ j (ope.iR b) x) y = -form x (μ (2 * 5 - 2 - j) (ope.iR b) y))
    (design : VacuumTraceDesign G ope.conformal) :
    Module.finrank ℂ (LinearMap.range ope.jacobiDefect) = 923963373393921 := by
  let ω := ope.conformal
  have hi : Function.LeftInverse ope.π ope.iP := ope.project_primary
  let coordinates := C48PrimaryGradeThree.splitOfRange vir grades ope.iP hi.injective primary_range
  let e := coordinates.val
  have coords := coordinates.property
  have liftP (a : P) : ∃ x ∈ C48PrimaryGradeThree.primary G ω form, (x : V) = ope.iP a :=
    Submodule.mem_map.mp (primary_range ▸ LinearMap.mem_range_self ope.iP a)
  have hP (a : P) : ope.iP a ∈ G.grade 3 := by
    obtain ⟨x, _, hx⟩ := liftP a
    rw [← hx]
    exact x.property
  have highestP (a : P) (r : ℤ) (hr : 0 < r) : μ (r + 1) ω (ope.iP a) = 0 := by
    obtain ⟨x, hx, hval⟩ := liftP a
    rw [← hval]
    exact (C48PrimaryGradeThree.mem_primary_iff vir grades h₁ x).mp hx r hr
  have hd := C48Character.primary_three_finrank_of_character grades h₁ f character e
  have hs : s.IsSymm := ⟨fun a b => by
    rw [← pairingThree, ← pairingThree, grades.symmetric.eq (ope.iP a)]⟩
  have descendant_pair {p : V} (highest : ∀ r : ℤ, 0 < r → μ (r + 1) ω p = 0)
      (n : ℤ) (hn : n < 1) (v : V) : form (μ n ω v) p = 0 := by
    have h := virAdj (1 - n) v p
    rw [show 1 - (1 - n) = n by omega, highest (1 - n) (by omega), map_zero] at h
    exact h
  have translation_pair {p : V} (highest : ∀ r : ℤ, 0 < r → μ (r + 1) ω p = 0)
      (v : V) : form (F.translation v) p = 0 := by
    rw [translate]
    exact descendant_pair highest 0 (by decide) v
  have vacuum_orthogonal (y : P) : form (μ (-2) ω F.vacuum) (ope.iP y) = 0 :=
    descendant_pair (highestP y) (-2) (by decide) F.vacuum
  have projected_pair {v : V} (hv : v ∈ G.grade 3) (y : P) :
      s (ope.π v) y = form v (ope.iP y) := by
    let z := e.symm ⟨v, hv⟩
    have split : v = ope.iP z.1 + z.2 • μ (-2) ω F.vacuum :=
      (congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)).symm.trans (coords z)
    rw [split, map_add, map_smul, ope.project_primary, ope.project_vacuum, smul_zero, add_zero,
      form.map_add₂, form.map_smul₂, vacuum_orthogonal, smul_zero, add_zero, pairingThree]
  have hp : ModePairings ope t := by
    constructor
    · intro a x y
      have pair (u v w : P) : form (μ 2 (ope.iP u) (ope.iP v)) (ope.iP w) =
          s (B (wedge u v)) w := by
        rw [ope.ope_two, form.map_sub₂, form.map_smul₂, vacuum_orthogonal, smul_zero, sub_zero,
          pairingThree]
      have adj := adjP x 2 (ope.iP a) (ope.iP y)
      rw [show (2 * 3 - 2 - 2 : ℤ) = 2 by decide, pair, grades.symmetric.eq (ope.iP a), pair,
        wedge_swap a x, map_neg, s.map_neg₂] at adj
      rw [ope.primaryAction_apply]
      exact (neg_injective adj).trans (hs.eq _ _)
    · intro r x y
      change s (ope.π (μ 4 (ope.iR r) (ope.iP x))) y = _
      rw [projected_pair (by simpa using G.mode_mem (hR r) (hP x) 4)]
      obtain ⟨finite, skew⟩ := (SkewSymmetry.skew_symmetry F (ope.iR r) (ope.iP x)).1 4
      let term (j : ℕ) := (((-1 : ℂ) ^ (4 + (j : ℤ) + 1)) / (j.factorial : ℂ)) •
        (F.translation ^ j) (μ (4 + j) (ope.iP x) (ope.iR r))
      change μ 4 (ope.iR r) (ope.iP x) = ∑ᶠ j, term j at skew
      change Function.HasFiniteSupport term at finite
      have skew_pair : form (μ 4 (ope.iR r) (ope.iP x)) (ope.iP y) =
          -form (μ 4 (ope.iP x) (ope.iR r)) (ope.iP y) := by
        change form.flip (ope.iP y) (μ 4 (ope.iR r) (ope.iP x)) = _
        rw [skew, map_finsum _ finite, finsum_eq_single _ 0]
        · change form (term 0) (ope.iP y) = _
          norm_num [term, Module.End.one_apply]
        · intro j hj
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
          change form (term (k + 1)) (ope.iP y) = 0
          dsimp only [term]
          rw [form.map_smul₂, pow_succ', Module.End.mul_apply,
            translation_pair (highestP y), smul_zero]
      rw [skew_pair, adjP x, show (2 * 3 - 2 - 4 : ℤ) = 0 by decide, neg_neg]
      -- The weight-five primary pairs only with the primary term of the OPE.
      have orthogonal (n : ℤ) (hn : n < 1) (v : V) :
          form (ope.iR r) (μ n ope.conformal v) = 0 :=
        (grades.symmetric.eq _ _).trans (descendant_pair (highestR r) n hn v)
      have orthogonal_translation (v : V) : form (ope.iR r) (F.translation v) = 0 :=
        (grades.symmetric.eq _ _).trans (translation_pair (highestR r) v)
      rw [ope.ope_zero]
      simp only [map_add, map_sub, map_smul, orthogonal_translation, smul_zero, add_zero, pairingFive]
      rw [orthogonal (-1) (by decide) (ope.iP (B (wedge x y))),
        orthogonal (-4) (by decide) F.vacuum,
        orthogonal (-2) (by decide) (μ (-1) ope.conformal F.vacuum)]
      simp
  have homega : ω ∈ G.grade 2 := by rw [grades.conformal_span]; exact Submodule.mem_span_singleton_self _
  have hvac : F.vacuum ∈ G.grade 0 := by rw [grades.vacuum_span]; exact Submodule.mem_span_singleton_self _
  have vacAdj (r : ℤ) (x : V) :
      form F.vacuum (μ (1 - r) ω x) = form (μ (r + 1) ω F.vacuum) x := by
    rw [grades.symmetric.eq F.vacuum, virAdj, grades.symmetric.eq x]
  have commP (a : P) := primary_commutator ope.translation_mode
    (ope.conformal_translation a) (h := 3) (by simpa using ope.conformal_weight a) (highestP a)
  have modesP (a : P) : OddPrimaryModes F ω form 3 (ope.iP a) :=
    ⟨fun m j => commP a m j F.vacuum, adjP a⟩
  have commR (b : R) := primary_commutator ope.translation_mode (by rw [translate])
    (h := 5) (by simpa using weightFive b) (highestR b)
  have modesR (b : R) : OddPrimaryModes F ω form 5 (ope.iR b) :=
    ⟨fun m j => commR b m j F.vacuum, adjR b⟩
  have ward {h k : ℤ} {a b : V} (ha : a ∈ G.grade h) (hb : b ∈ G.grade k)
      (aModes : OddPrimaryModes F ω form h a)
      (comm : ∀ r > (0 : ℤ), ∀ j, μ (r + 1) ω (μ j a b) - μ j a (μ (r + 1) ω b) =
        (((r + 1) * (h - 1) - j : ℤ) : ℂ) • μ (r + j) a b)
      (primary : ∀ r > (0 : ℤ), μ (r + 1) ω b = 0)
      (block : Fin 7) (i : ℕ) (hw : weight block = h + k - i) :
      onePoint G ha hb i =
        (wardCoefficient block h ((i : ℤ) - 1) : ℂ) * form b (μ (h - k - 1) a F.vacuum) := by
    have hi : weight block + ((i : ℤ) - 1) = h + k - 1 := by omega
    have hv : μ ((i : ℤ) - 1) a b ∈ G.grade (weight block) := by
      simpa only [show h + k - ((i : ℤ) - 1) - 1 = weight block by omega] using
        G.mode_mem ha hb ((i : ℤ) - 1)
    have readout : onePoint G ha hb i = G.zeroModeTrace (weight block) (μ ((i : ℤ) - 1) a b) := by
      rw [G.zeroModeTrace_eq hv]
      unfold onePoint
      apply congrArg (LinearMap.trace ℂ (G.grade 3))
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change μ (h + k - i + 3 - 3 - 1) (μ ((i : ℤ) - 1) a b) x =
        μ (weight block + 3 - 3 - 1) (μ ((i : ℤ) - 1) a b) x
      rw [hw]
    have wordTrace (q : Fin (words block).length) := by
      have hu := vacuumWord_mem_grade G homega hvac (word block q)
      have fact := certificate_wordTrace ope.iP e coords hd vir translate highestP ope.conformal_weight
        homega h₁ grades.vacuum_span (form F.vacuum) grades.vacuum_norm block q hu
      rw [← G.zeroModeTrace_eq hu, word_weight block q] at fact
      exact fact
    rw [readout]
    exact projected_iterate_trace grades ha hb aModes comm primary vacAdj vir design.projection
      design.fix_vacuum design.commute_positive block _ hi (G.zeroModeTrace (weight block))
      (by rw [G.zeroModeTrace_eq hv, G.zeroModeTrace_eq (design.map_grade hv)]
          exact design.trace_design block hv)
      (design.spanning_words block hv) wordTrace
  have equal_pair {h : ℤ} (a b : V) :
      form b (μ (h - h - 1) a F.vacuum) = form b a := by
    rw [sub_self, zero_sub, show μ (-1) a F.vacuum = a from F.creation a]
  have mixed_pair (a : P) (b : R) :
      form (ope.iR b) (μ (3 - 5 - 1) (ope.iP a) F.vacuum) = 0 := by
    have create : μ (-3) (ope.iP a) F.vacuum =
        (2 : ℂ)⁻¹ • F.translation (F.translation (ope.iP a)) := by
      change VertexOperator.ncoeff (F.stateField (ope.iP a)) (-3) F.vacuum = _
      simpa only [show (-(2 : ℤ) - 1) = -3 by decide, show (2 : ℕ).factorial = 2 by decide,
        Nat.cast_ofNat, pow_two, Module.End.mul_apply] using SkewSymmetry.creation_coeff F (ope.iP a) 2
    rw [show (3 - 5 - 1 : ℤ) = -3 by decide, create, grades.symmetric.eq (ope.iR b),
      form.map_smul₂, translation_pair (highestR b), smul_zero]
  obtain ⟨c₀, c₁, c₂, d₀, d₁, d₂, d₃, d₄⟩ := one_point_scalar_table
  apply jacobi_full_rank_c48_of_one_point_traces G ope hn hs t ht hp hd h₁ hP hR e coords
    grades pairingThree modesP modesR
  · intro a b
    have row (block : Fin 7) (i : ℕ) (hw : weight block = 3 + 3 - i) :=
      (ward (hP a) (hP b) (modesP a) (fun r _ j => commP a r j (ope.iP b))
        (highestP b) block i hw).trans (by rw [equal_pair, pairingThree, hs.eq b a])
    refine ⟨?_, ?_, ?_⟩
    · simpa [c₀] using row 2 0 (by decide)
    · simpa [c₁] using row 1 1 (by decide)
    · simpa [c₂] using row 0 2 (by decide)
  · intro a b
    have row (block : Fin 7) (i : ℕ) (hw : weight block = 5 + 5 - i) :=
      (ward (hR a) (hR b) (modesR a) (fun r _ j => commR a r j (ope.iR b))
        (highestR b) block i hw).trans (by rw [equal_pair, pairingFive])
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [d₀] using row 6 0 (by decide)
    · simpa [d₁] using row 5 1 (by decide)
    · simpa [d₂] using row 4 2 (by decide)
    · simpa [d₃] using row 3 3 (by decide)
    · simpa [d₄] using row 2 4 (by decide)
  · intro a b i hi
    let block : Fin 7 := ⟨4 - i, by omega⟩
    have hw : weight block = 3 + 5 - i := by dsimp [block, weight]; omega
    rw [ward (hP a) (hR b) (modesP a) (fun r _ j => commP a r j (ope.iR b))
      (highestR b) block i hw, mixed_pair, mul_zero]

end VacuumDesign

#print axioms trace_weightThree_pair
#print axioms trace_weightFive_pair
#print axioms trace_mixed_pair
#print axioms projected_weightThree_correction
#print axioms projected_weightFive_trace
#print axioms projected_mixed_trace
#print axioms primary_derivation_eq_zero
#print axioms weightFive_contraction_of_mode_trace
#print axioms weightThree_contraction_of_mode_trace
#print axioms mixed_contraction_of_mode_trace
#print axioms ward_contractions_of_mode_traces
#print axioms jacobi_full_rank_c48_of_mode_traces
#print axioms weightFive_block
#print axioms jacobi_full_rank_c48_of_one_point_traces
#print axioms jacobi_full_rank_c48_of_vacuum_trace_design

end

end D5.S3.VertexAlgebra.StateField.C48MixedPrimaryTrace
