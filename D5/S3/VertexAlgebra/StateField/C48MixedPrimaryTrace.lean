/- GID: D5/S3/VertexAlgebra/StateField/C48MixedPrimaryTrace
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The c=48 two-zero-mode trace coefficients and the primary trace contraction. -/

import D5.S3.VertexAlgebra.StateField.GradeThreeTraceReduction
import D5.S3.VertexAlgebra.StateField.C48MixedPrimarySpectrum

/-! Ordinary one-point coefficients as explicit inputs to the finite grade-three trace. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48MixedPrimaryTrace

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open BorcherdsPermutations (modesOfStateField)
open scoped BigOperators

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {F : StateFieldVertexAlgebra V} (G : Grading F)

/-- The ordinary grade-three one-point coefficient of the iterate state a_(i-1)b. -/
def onePoint {h k : ℤ} {a b : V} (ha : a ∈ G.grade h) (hb : b ∈ G.grade k)
    (i : ℕ) : ℂ :=
  LinearMap.trace ℂ (G.grade 3) (G.iterateBlock ha hb i 3)

/-- The trace of the two orders of the pair after moving it to the lower grade. -/
def lowerPairTrace {h k : ℤ} {a b : V} (ha : a ∈ G.grade h) (hb : b ∈ G.grade k)
    (d : ℤ) : ℂ :=
  LinearMap.trace ℂ (G.grade d) (G.modeProduct ha hb d 3 + G.modeProduct hb ha d 3)

variable [FiniteDimensional ℂ (G.grade 0)] [FiniteDimensional ℂ (G.grade 2)]
  [FiniteDimensional ℂ (G.grade 3)]

/-- The three ordinary one-point inputs for two weight-three primaries give the
full grade-three coefficient, with the grade-two and vacuum traces included. -/
theorem trace_weightThree_pair {a b : V} (ha : a ∈ G.grade 3) (hb : b ∈ G.grade 3)
    (h₁ : G.grade 1 = ⊥) (pairing : ℂ)
    (z₀ : onePoint G ha hb 0 = (-83044419 / 4 : ℂ) * pairing)
    (z₁ : onePoint G ha hb 1 = 19196720 * pairing)
    (z₂ : onePoint G ha hb 2 = -17658520 * pairing)
    (t₂ : lowerPairTrace G ha hb 2 = (-3 / 4 : ℂ) * pairing)
    (t₀ : lowerPairTrace G ha hb 0 = -2 * pairing) :
    LinearMap.trace ℂ (G.grade 3) (G.modeProduct ha hb 3 3) = -26182 * pairing := by
  have ht := G.two_zero_mode_trace_grade_three (h := 3) (by decide) ha hb h₁
  change _ = (∑ i ∈ Finset.range 3, ((2 : ℕ).choose i : ℂ) * onePoint G ha hb i) -
    lowerPairTrace G ha hb 2 - lowerPairTrace G ha hb 0 at ht
  rw [ht, t₂, t₀]
  norm_num [Finset.sum_range_succ, Nat.choose, z₀, z₁, z₂]
  ring

/-- The five ordinary one-point inputs for two weight-five primaries give the
grade-three coefficient when the lower-grade contributions vanish. -/
theorem trace_weightFive_pair {a b : V} (ha : a ∈ G.grade 5) (hb : b ∈ G.grade 5)
    (h₁ : G.grade 1 = ⊥) (pairing : ℂ)
    (z₀ : onePoint G ha hb 0 = (-453849967 / 6 : ℂ) * pairing)
    (z₁ : onePoint G ha hb 1 = 67135600 * pairing)
    (z₂ : onePoint G ha hb 2 = (-473517825 / 8 : ℂ) * pairing)
    (z₃ : onePoint G ha hb 3 = (621461275 / 12 : ℂ) * pairing)
    (z₄ : onePoint G ha hb 4 = (-538994525 / 12 : ℂ) * pairing)
    (t₂ : lowerPairTrace G ha hb 2 = 0) (t₀ : lowerPairTrace G ha hb 0 = 0) :
    LinearMap.trace ℂ (G.grade 3) (G.modeProduct ha hb 3 3) = -82 * pairing := by
  have ht := G.two_zero_mode_trace_grade_three (h := 5) (by decide) ha hb h₁
  change _ = (∑ i ∈ Finset.range 5, ((4 : ℕ).choose i : ℂ) * onePoint G ha hb i) -
    lowerPairTrace G ha hb 2 - lowerPairTrace G ha hb 0 at ht
  rw [ht, t₂, t₀]
  norm_num [Finset.sum_range_succ, Nat.choose, z₀, z₁, z₂, z₃, z₄]
  ring

/-- The mixed ordinary one-point and lower-grade inputs give zero mixed trace. -/
theorem trace_mixed_pair {a b : V} (ha : a ∈ G.grade 3) (hb : b ∈ G.grade 5)
    (h₁ : G.grade 1 = ⊥)
    (z : ∀ i < 3, onePoint G ha hb i = 0)
    (t₂ : lowerPairTrace G ha hb 2 = 0) (t₀ : lowerPairTrace G ha hb 0 = 0) :
    LinearMap.trace ℂ (G.grade 3) (G.modeProduct ha hb 3 3) = 0 := by
  have ht := G.two_zero_mode_trace_grade_three (h := 3) (by decide) ha hb h₁
  change _ = (∑ i ∈ Finset.range 3, ((2 : ℕ).choose i : ℂ) * onePoint G ha hb i) -
    lowerPairTrace G ha hb 2 - lowerPairTrace G ha hb 0 at ht
  rw [ht, t₂, t₀]
  simp [z 0 (by decide), z 1 (by decide), z 2 (by decide), Finset.sum_range_succ]

section Primary

open C48MixedPrimaryOPE (LocalOPE ModePairings W W_pairing W_wedge_apply wedge wedge_ext
  exteriorAdjoint exteriorAdjoint_pairing)
open LinearMap (BilinForm)

variable {P U R : Type*} [AddCommGroup P] [Module ℂ P] [FiniteDimensional ℂ P]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup R] [Module ℂ R]
  {s : BilinForm ℂ P} {B : (⋀[ℂ]^2 P) →ₗ[ℂ] P} {D : (⋀[ℂ]^2 P) →ₗ[ℂ] R}
variable (ope : LocalOPE (Q := U) F s B D)

local notation "μ" => modesOfStateField F.stateField
local notation "vacuumLine" => μ (-2) ope.conformal F.vacuum

private theorem trace_prod_diagonal (T : Module.End ℂ (P × ℂ)) :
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

/-- The grade-three vacuum line contributes two rank-one terms to a pair of
weight-three modes. The off-diagonal blocks follow from the local OPE. -/
theorem projected_weightThree_correction (a b : P)
    (ha : ope.iP a ∈ G.grade 3) (hb : ope.iP b ∈ G.grade 3)
    (e : (P × ℂ) ≃ₗ[ℂ] G.grade 3) (hs : s.IsSymm)
    (coords : ∀ x : P × ℂ, (e x : V) = ope.iP x.1 + x.2 • vacuumLine) :
    LinearMap.trace ℂ P ((ope.primaryAction a).comp (ope.primaryAction b)) =
      LinearMap.trace ℂ (G.grade 3) (G.modeProduct ha hb 3 3) + (3 / 4 : ℂ) * s a b := by
  have block (c : P) (hc : ope.iP c ∈ G.grade 3) (x : P × ℂ) :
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
  let T := e.symm.conj (G.modeProduct ha hb 3 3)
  have eval (x : P × ℂ) :
      T x = (ope.primaryAction a (ope.primaryAction b x.1 + (6 * x.2) • b) +
          (6 * (-s b x.1 / 16)) • a,
        -s a (ope.primaryAction b x.1 + (6 * x.2) • b) / 16) := by
    change e.symm (G.modeBlock ha 3 3 (G.modeBlock hb 3 3 (e x))) = _
    rw [← e.apply_symm_apply (G.modeBlock hb 3 3 (e x)), block a ha, block b hb]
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

/-- The compressed weight-five trace pairing determines the full contraction
DD*, using the determinant pairing on the exterior square. -/
theorem weightFive_contraction_of_mode_trace (hn : s.Nondegenerate)
    (hs : s.IsSymm) (t : BilinForm ℂ R) (ht : t.Nondegenerate) (hp : ModePairings ope t)
    (tracePair : ∀ x y : R,
      LinearMap.trace ℂ P ((ope.weightFiveAction x).comp (ope.weightFiveAction y)) =
        -82 * t y x) :
    D.comp (exteriorAdjoint hn t D) = (41 : ℂ) • LinearMap.id := by
  have trace_wedge (y : R) :
      (LinearMap.trace ℂ P).comp
        (((LinearMap.llcomp ℂ P P P).flip (ope.weightFiveAction y)).comp (W s)) =
      (2 : ℂ) • (t y).comp D := by
    apply wedge_ext
    intro a b
    let A := ope.weightFiveAction y
    have hw : W s (wedge a b) = (s b).smulRight a - (s a).smulRight b := by
      ext z
      simp [W_wedge_apply]
    have compose (f : P →ₗ[ℂ] ℂ) (x : P) :
        (f.smulRight x).comp A = (f.comp A).smulRight x := rfl
    change LinearMap.trace ℂ P ((W s (wedge a b)).comp A) = 2 * t y (D (wedge a b))
    rw [hw, LinearMap.sub_comp, map_sub, compose, compose, LinearMap.trace_smulRight,
      LinearMap.trace_smulRight]
    change s b (A a) - s a (A b) = _
    rw [hs.eq b (A a), hs.eq a (A b)]
    change s (ope.weightFiveAction y a) b - s (ope.weightFiveAction y b) a = _
    rw [hp.weightFive, hp.weightFive, LocalOPE.wedge_swap b a, map_neg, map_neg]
    ring
  have mode (x : R) : ope.weightFiveAction x = -W s (exteriorAdjoint hn t D x) := by
    ext a
    apply (s.toDual hn).injective
    ext b
    change s (ope.weightFiveAction x a) b = s (-W s (exteriorAdjoint hn t D x) a) b
    simp only [LinearMap.neg_apply, map_neg, W_pairing, neg_neg, exteriorAdjoint_pairing,
      hp.weightFive]
  apply LinearMap.ext
  intro x
  have contraction (x y : R) :
      t y (D (exteriorAdjoint hn t D x)) = 41 * t y x := by
    have hw := LinearMap.congr_fun (trace_wedge y) (exteriorAdjoint hn t D x)
    change LinearMap.trace ℂ P ((W s (exteriorAdjoint hn t D x)).comp
      (ope.weightFiveAction y)) = 2 * t y (D (exteriorAdjoint hn t D x)) at hw
    have hx := tracePair x y
    rw [mode x, LinearMap.neg_comp, map_neg, hw] at hx
    linear_combination -hx / 2
  apply eq_of_sub_eq_zero
  apply ht.flip.1
  intro z
  change t z (D (exteriorAdjoint hn t D x) - (41 : ℂ) • x) = 0
  rw [map_sub, contraction, map_smul, smul_eq_mul, sub_self]

end Primary

#print axioms trace_weightThree_pair
#print axioms trace_weightFive_pair
#print axioms trace_mixed_pair
#print axioms projected_weightThree_correction
#print axioms projected_weightFive_trace
#print axioms weightFive_contraction_of_mode_trace

end

end D5.S3.VertexAlgebra.StateField.C48MixedPrimaryTrace
