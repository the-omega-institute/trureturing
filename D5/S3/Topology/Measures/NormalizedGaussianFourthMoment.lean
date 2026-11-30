/- GID: D5/S3/Topology/Measures/NormalizedGaussianFourthMoment
   generality: G
   mirror-B: D5/B/S3/Topology/Measures/NormalizedGaussianFourthMoment
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Joint fourth moments of normalized standard Gaussian vectors. -/

import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Radial normalization and fourth moments for the actual standard Gaussian measure. -/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace D5.S3.Topology.Measures.NormalizedGaussianFourthMoment

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Radial normalization, defined to be zero at the origin. -/
def direction (x : E) : E := ‖x‖⁻¹ • x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_direction_le (x : E) : ‖direction x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx, direction]
  · rw [direction, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_direction (x : E) (hx : x ≠ 0) : ‖direction x‖ = 1 := by
  rw [direction, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private theorem measurable_direction : Measurable (direction : E → E) := by
  unfold direction
  fun_prop

/-- Normalized Gaussian joint moment evaluated in four directions. -/
def fourth (a b c d : E) : ℝ :=
  ∫ x, ⟪a, direction x⟫ * ⟪b, direction x⟫ * ⟪c, direction x⟫ *
    ⟪d, direction x⟫ ∂stdGaussian E

/-- The normalized fourth-order integrand is bounded and integrable. -/
theorem integrable_four (a b c d : E) :
    Integrable (fun x : E => ⟪a, direction x⟫ * ⟪b, direction x⟫ *
      ⟪c, direction x⟫ * ⟪d, direction x⟫) (stdGaussian E) := by
  have hm : Measurable (direction : E → E) := measurable_direction
  refine Integrable.of_bound (by fun_prop) (‖a‖ * ‖b‖ * ‖c‖ * ‖d‖) (ae_of_all _ ?_)
  intro x
  have h (v : E) : ‖⟪v, direction x⟫‖ ≤ ‖v‖ :=
    (norm_inner_le_norm v _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_direction_le x))
  simp only [norm_mul]
  gcongr <;> apply h

private theorem fourth_isometry (f : E ≃ₗᵢ[ℝ] E) (a b c d : E) :
    fourth (f a) (f b) (f c) (f d) = fourth a b c d := by
  have hm : Measurable (direction : E → E) := measurable_direction
  unfold fourth
  conv_lhs => rw [← stdGaussian_map f, integral_map f.continuous.measurable.aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))]
  apply integral_congr_ae
  filter_upwards with x
  have he : direction (f x) = f (direction x) := by simp [direction]
  simp only [he, f.inner_map_map]

omit [BorelSpace E] in
private theorem fourth_perm (a b c d : E) :
    fourth a b c d = fourth a c b d := by
  unfold fourth
  congr 1
  funext x
  ring

private theorem fourth_diagonal_eq (a b : E) (h : ‖a‖ = ‖b‖) :
    fourth a a a a = fourth b b b b := by
  let f := (ℝ ∙ (a - b))ᗮ.reflection
  have hf : f a = b := Submodule.reflection_sub h
  simpa only [hf] using (fourth_isometry f a a a a).symm

omit [BorelSpace E] in
private theorem fourth_neg (a b c d : E) :
    fourth (-a) b c d = -fourth a b c d := by
  unfold fourth
  rw [← integral_neg]
  congr 1
  funext x
  simp

private theorem fourth_odd (a b c d : E) (hab : ⟪a, b⟫ = 0)
    (hac : ⟪a, c⟫ = 0) (had : ⟪a, d⟫ = 0) :
    fourth a b c d = 0 := by
  let f := (ℝ ∙ a)ᗮ.reflection
  have ha : f a = -a := Submodule.reflection_orthogonalComplement_singleton_eq_neg a
  have hb : f b = b := Submodule.reflection_mem_subspace_eq_self
    ((Submodule.mem_orthogonal_singleton_iff_inner_left).2 (by rwa [real_inner_comm]))
  have hc : f c = c := Submodule.reflection_mem_subspace_eq_self
    ((Submodule.mem_orthogonal_singleton_iff_inner_left).2 (by rwa [real_inner_comm]))
  have hd : f d = d := Submodule.reflection_mem_subspace_eq_self
    ((Submodule.mem_orthogonal_singleton_iff_inner_left).2 (by rwa [real_inner_comm]))
  have h := fourth_isometry f a b c d
  rw [ha, hb, hc, hd, fourth_neg] at h
  linarith

omit [BorelSpace E] in
private theorem fourth_diag_smul (r : ℝ) (a : E) :
    fourth (r • a) (r • a) (r • a) (r • a) = r^4 * fourth a a a a := by
  unfold fourth
  rw [← integral_const_mul]
  congr 1
  funext x
  simp only [real_inner_smul_left]
  ring

private theorem fourth_pair_relation (a b : E)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) :
    fourth a a a a = 3 * fourth a a b b := by
  have hba := fourth_diagonal_eq a b (ha.trans hb.symm)
  let r := Real.sqrt 2
  have hr : r^2 = 2 := Real.sq_sqrt (by norm_num)
  have hrn : 0 ≤ r := Real.sqrt_nonneg _
  have hnorm (v : E) (hv : ‖v‖^2 = 2) : ‖v‖ = ‖r • a‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hrn, ha, mul_one]
    nlinarith [norm_nonneg v]
  have hp : fourth (a + b) (a + b) (a + b) (a + b) =
      4 * fourth a a a a := by
    rw [fourth_diagonal_eq _ _ (hnorm _ (by rw [norm_add_sq_real, ha, hb, hab]; norm_num)),
      fourth_diag_smul, show r^4 = 4 by nlinarith [sq_nonneg (r^2 - 2)]]
  have hm : fourth (a - b) (a - b) (a - b) (a - b) =
      4 * fourth a a a a := by
    rw [fourth_diagonal_eq _ _ (hnorm _ (by rw [norm_sub_sq_real, ha, hb, hab]; norm_num)),
      fourth_diag_smul, show r^4 = 4 by nlinarith [sq_nonneg (r^2 - 2)]]
  have he : fourth (a+b) (a+b) (a+b) (a+b) +
      fourth (a-b) (a-b) (a-b) (a-b) =
      2 * fourth a a a a + 2 * fourth b b b b + 12 * fourth a a b b := by
    unfold fourth
    rw [← integral_add (integrable_four _ _ _ _) (integrable_four _ _ _ _),
      ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_four a a a a).const_mul 2)
        ((integrable_four b b b b).const_mul 2),
      ← integral_add (f := fun x : E => 2 * (⟪a, direction x⟫ * ⟪a, direction x⟫ *
          ⟪a, direction x⟫ * ⟪a, direction x⟫) +
          2 * (⟪b, direction x⟫ * ⟪b, direction x⟫ * ⟪b, direction x⟫ * ⟪b, direction x⟫))
        (((integrable_four a a a a).const_mul 2).add ((integrable_four b b b b).const_mul 2))
        ((integrable_four a a b b).const_mul 12)]
    congr 1
    funext x
    simp only [inner_add_left, inner_sub_left]
    ring
  linarith

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private theorem ae_gaussian_ne_zero (b : OrthonormalBasis ι ℝ E) :
    ∀ᵐ x ∂stdGaussian E, x ≠ 0 := by
  classical
  let i : ι := Classical.choice inferInstance
  have hmeas : Measurable (fun z : ι → ℝ => ∑ j, z j • b j) :=
    Finset.measurable_sum _ (fun j _ => (measurable_pi_apply j).smul_const (b j))
  rw [stdGaussian_eq_map_pi_orthonormalBasis b]
  apply (ae_map_iff hmeas.aemeasurable (p := fun x : E => x ≠ 0)
    (by convert (measurableSet_singleton (0 : E)).compl using 1; ext x; simp)).2
  have hi : ∀ᵐ z : ι → ℝ ∂Measure.pi (fun _ : ι => gaussianReal 0 1), z i ≠ 0 :=
    (measurePreserving_eval (μ := fun _ : ι => gaussianReal 0 1) i).quasiMeasurePreserving.ae
      (by
        have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
        exact (gaussianReal 0 1).ae_ne 0)
  filter_upwards [hi] with z hz h
  apply hz
  have hz' := congrArg (fun x : E => ⟪b i, x⟫) h
  simpa [inner_sum, real_inner_smul_right, b.inner_eq_ite, eq_comm] using hz'

private theorem fourth_diagonal_value (b : OrthonormalBasis ι ℝ E) (i : ι) :
    fourth (b i) (b i) (b i) (b i) =
      3 / ((Fintype.card ι : ℝ) * (Fintype.card ι + 2)) := by
  classical
  let a := fourth (b i) (b i) (b i) (b i)
  have hd (j : ι) : fourth (b j) (b j) (b j) (b j) = a :=
    fourth_diagonal_eq _ _ (by simp)
  have hp (j k : ι) (h : j ≠ k) : fourth (b j) (b j) (b k) (b k) = a/3 := by
    have he := fourth_pair_relation (b j) (b k) (by simp) (by simp)
      (by simp [b.inner_eq_ite, h])
    rw [hd] at he
    linarith
  have hsum : (∑ j : ι, ∑ k : ι, fourth (b j) (b j) (b k) (b k)) = 1 := by
    unfold fourth
    have he (j : ι) : (∑ k : ι, ∫ x, ⟪b j, direction x⟫ * ⟪b j, direction x⟫ *
          ⟪b k, direction x⟫ * ⟪b k, direction x⟫ ∂stdGaussian E) =
        ∫ x, ∑ k : ι, ⟪b j, direction x⟫ * ⟪b j, direction x⟫ *
          ⟪b k, direction x⟫ * ⟪b k, direction x⟫ ∂stdGaussian E :=
      (integral_finsetSum _ (fun k _ => integrable_four _ _ _ _)).symm
    simp_rw [he]
    rw [← integral_finsetSum _ (fun j _ => integrable_finsetSum _
      (fun k _ => integrable_four _ _ _ _))]
    rw [show (1 : ℝ) = ∫ _ : E, (1 : ℝ) ∂stdGaussian E by simp]
    apply integral_congr_ae
    filter_upwards [ae_gaussian_ne_zero b] with x hx
    have hp (j k : ι) : ⟪b j, direction x⟫ * ⟪b j, direction x⟫ *
          ⟪b k, direction x⟫ * ⟪b k, direction x⟫ =
        ⟪b j, direction x⟫^2 * ⟪b k, direction x⟫^2 := by ring
    simp_rw [hp, ← Finset.mul_sum, b.sum_sq_inner_right, norm_direction x hx, one_pow,
      mul_one]
    rw [b.sum_sq_inner_right, norm_direction x hx, one_pow]
  have hs (j : ι) : (∑ k : ι, fourth (b j) (b j) (b k) (b k)) =
      a + (Fintype.card ι - 1 : ℝ) * (a/3) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hd]
    congr 1
    rw [Finset.sum_congr rfl (fun k hk => hp j k (Ne.symm (Finset.mem_erase.mp hk).1))]
    simp [Finset.card_erase_of_mem, Nat.cast_sub (Fintype.card_pos (α := ι))]
  simp_rw [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  change a = _
  apply (eq_div_iff (by positivity)).2
  linarith [show (Fintype.card ι : ℝ) * (a + (Fintype.card ι - 1) * (a/3)) =
      a * ((Fintype.card ι : ℝ) * (Fintype.card ι + 2)) / 3 by ring]

omit [BorelSpace E] in
private theorem fourth_rotate (a b c d : E) :
    fourth a b c d = fourth b c d a := by
  unfold fourth
  congr 1
  funext x
  ring

omit [BorelSpace E] in
private theorem fourth_swap (a b c d : E) :
    fourth a b c d = fourth b a c d := by
  unfold fourth
  congr 1
  funext x
  ring

omit [BorelSpace E] in
private theorem fourth_swap_last (a b c d : E) :
    fourth a b c d = fourth a b d c := by
  unfold fourth
  congr 1
  funext x
  ring

omit [Nonempty ι] in
private theorem fourth_unique (b : OrthonormalBasis ι ℝ E) (i j k l : ι)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) :
    fourth (b i) (b j) (b k) (b l) = 0 :=
  fourth_odd _ _ _ _ (b.inner_eq_zero hij) (b.inner_eq_zero hik) (b.inner_eq_zero hil)

private theorem fourth_two_pairs (b : OrthonormalBasis ι ℝ E) (i j : ι) (hij : i ≠ j) :
    fourth (b i) (b i) (b j) (b j) =
      1 / ((Fintype.card ι : ℝ) * (Fintype.card ι + 2)) := by
  have h := fourth_pair_relation (b i) (b j) (by simp) (by simp) (b.inner_eq_zero hij)
  rw [fourth_diagonal_value b i, div_eq_mul_inv] at h
  rw [one_div]
  linarith

/-- The normalized Gaussian fourth moment tensor is the sum of the three
Kronecker pairings, with denominator N(N+2). This includes dimension one. -/
theorem fourth_orthonormal (b : OrthonormalBasis ι ℝ E) [DecidableEq ι] (i j k l : ι) :
    fourth (b i) (b j) (b k) (b l) =
      ((if i = j ∧ k = l then 1 else 0) + (if i = k ∧ j = l then 1 else 0) +
        (if i = l ∧ j = k then 1 else 0)) /
        ((Fintype.card ι : ℝ) * (Fintype.card ι + 2)) := by
  by_cases hij : i = j
  · subst j
    by_cases hik : i = k
    · subst k
      by_cases hil : i = l
      · subst l
        norm_num
        exact fourth_diagonal_value b i
      · rw [fourth_rotate _ _ _ _, fourth_rotate _ _ _ _, fourth_rotate _ _ _ _,
          fourth_unique b l i i i (Ne.symm hil) (Ne.symm hil) (Ne.symm hil)]
        simp [hil]
    · by_cases hkl : k = l
      · subst l
        simpa [hik] using fourth_two_pairs b i k hik
      · rw [fourth_rotate _ _ _ _, fourth_rotate _ _ _ _,
          fourth_unique b k l i i hkl (Ne.symm hik) (Ne.symm hik)]
        simp [hik, hkl]
  · by_cases hik : i = k
    · subst k
      by_cases hjl : j = l
      · subst l
        rw [fourth_perm]
        simpa [hij] using fourth_two_pairs b i j hij
      · rw [fourth_swap, fourth_unique b j i i l (Ne.symm hij) (Ne.symm hij) hjl]
        simp [hij, Ne.symm hij, hjl]
    · by_cases hil : i = l
      · subst l
        by_cases hjk : j = k
        · subst k
          rw [fourth_swap_last, fourth_perm]
          simpa [hij] using fourth_two_pairs b i j hij
        · rw [fourth_swap, fourth_unique b j i k i (Ne.symm hij) hjk (Ne.symm hij)]
          simp [hij, hik, hjk]
      · rw [fourth_unique b i j k l hij hik hil]
        simp [hij, hik, hil]


end

end D5.S3.Topology.Measures.NormalizedGaussianFourthMoment
