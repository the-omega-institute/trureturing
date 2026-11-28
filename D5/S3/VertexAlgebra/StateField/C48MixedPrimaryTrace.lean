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

open C48MixedPrimaryOPE (LocalOPE ModePairings WardContractions W W_pairing W_wedge_apply
  wedge wedge_ext exteriorAdjoint exteriorAdjoint_pairing mode_factorizations jacobi_full_rank_c48)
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

omit [FiniteDimensional ℂ (G.grade 0)] [FiniteDimensional ℂ (G.grade 2)]
  [FiniteDimensional ℂ (G.grade 3)] [FiniteDimensional ℂ P] in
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
private theorem trace_W_comp_W (hs : s.IsSymm) (u v : ⋀[ℂ]^2 P) :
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

/-- The explicit ordinary grade-three one-point coefficients and lower-grade traces
imply the exact c=48 Jacobi rank through the primary–vacuum splitting. -/
theorem jacobi_full_rank_c48_of_one_point_traces (hn : s.Nondegenerate) (hs : s.IsSymm)
    (t : BilinForm ℂ R) (ht : t.Nondegenerate) (hp : ModePairings ope t)
    (hd : Module.finrank ℂ P = 42987519) (h₁ : G.grade 1 = ⊥)
    (hP : ∀ a, ope.iP a ∈ G.grade 3) (hR : ∀ r, ope.iR r ∈ G.grade 5)
    (e : (P × ℂ) ≃ₗ[ℂ] G.grade 3)
    (coords : ∀ x : P × ℂ, (e x : V) = ope.iP x.1 + x.2 • vacuumLine)
    (blockFive : ∀ r (x : P × ℂ), e.symm (G.modeBlock (hR r) 3 3 (e x)) =
      (ope.weightFiveAction r x.1, 0))
    (zThree : ∀ a b : P,
      onePoint G (hP a) (hP b) 0 = (-83044419 / 4 : ℂ) * s a b ∧
      onePoint G (hP a) (hP b) 1 = 19196720 * s a b ∧
      onePoint G (hP a) (hP b) 2 = -17658520 * s a b)
    (lowerThree : ∀ a b : P,
      lowerPairTrace G (hP a) (hP b) 2 = (-3 / 4 : ℂ) * s a b ∧
      lowerPairTrace G (hP a) (hP b) 0 = -2 * s a b)
    (zFive : ∀ a b : R,
      onePoint G (hR a) (hR b) 0 = (-453849967 / 6 : ℂ) * t b a ∧
      onePoint G (hR a) (hR b) 1 = 67135600 * t b a ∧
      onePoint G (hR a) (hR b) 2 = (-473517825 / 8 : ℂ) * t b a ∧
      onePoint G (hR a) (hR b) 3 = (621461275 / 12 : ℂ) * t b a ∧
      onePoint G (hR a) (hR b) 4 = (-538994525 / 12 : ℂ) * t b a)
    (lowerFive : ∀ a b : R,
      lowerPairTrace G (hR a) (hR b) 2 = 0 ∧
      lowerPairTrace G (hR a) (hR b) 0 = 0)
    (zMixed : ∀ (a : P) (b : R) (i : ℕ), i < 3 → onePoint G (hP a) (hR b) i = 0)
    (lowerMixed : ∀ (a : P) (b : R),
      lowerPairTrace G (hP a) (hR b) 2 = 0 ∧
      lowerPairTrace G (hP a) (hR b) 0 = 0) :
    Module.finrank ℂ (LinearMap.range ope.jacobiDefect) = 923963373393921 := by
  apply jacobi_full_rank_c48_of_mode_traces ope hn hs t ht hp _ _ _ hd
  · intro a b
    obtain ⟨z₀, z₁, z₂⟩ := zThree a b
    obtain ⟨t₂, t₀⟩ := lowerThree a b
    rw [projected_weightThree_correction G ope a b (hP a) (hP b) e hs coords,
      trace_weightThree_pair G (hP a) (hP b) h₁ (s a b) z₀ z₁ z₂ t₂ t₀, hs.eq b a]
    ring
  · intro a b
    obtain ⟨z₀, z₁, z₂, z₃, z₄⟩ := zFive a b
    obtain ⟨t₂, t₀⟩ := lowerFive a b
    rw [projected_weightFive_trace G ope a b (hR a) (hR b) e (blockFive a) (blockFive b),
      trace_weightFive_pair G (hR a) (hR b) h₁ (t b a) z₀ z₁ z₂ z₃ z₄ t₂ t₀]
  · intro a b
    obtain ⟨t₂, t₀⟩ := lowerMixed a b
    rw [projected_mixed_trace G ope a b (hP a) (hR b) e coords (blockFive b),
      trace_mixed_pair G (hP a) (hR b) h₁ (zMixed a b) t₂ t₀]

end Primary

#print axioms trace_weightThree_pair
#print axioms trace_weightFive_pair
#print axioms trace_mixed_pair
#print axioms projected_weightThree_correction
#print axioms projected_weightFive_trace
#print axioms projected_mixed_trace
#print axioms weightFive_contraction_of_mode_trace
#print axioms weightThree_contraction_of_mode_trace
#print axioms mixed_contraction_of_mode_trace
#print axioms ward_contractions_of_mode_traces
#print axioms jacobi_full_rank_c48_of_mode_traces
#print axioms jacobi_full_rank_c48_of_one_point_traces

end

end D5.S3.VertexAlgebra.StateField.C48MixedPrimaryTrace
