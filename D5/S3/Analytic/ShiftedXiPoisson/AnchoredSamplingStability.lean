/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingStability
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingStability
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Lagrange]
   utility: none
   digest: Determine the leading noise amplification for shrinking anchored Nyman samples. -/

import D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples
import Mathlib.Analysis.Matrix.Normed

/-! Anchored samples at fixed relative depths admit a rescaled inverse that extends to zero.
The scaling is determined by the highest coefficient of the multiplicity profile. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability

open Polynomial Set Filter
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples
open D5.S3.Analytic.ShiftedXiPoisson.MultiplicityInversion (multiplicityCoefficient)
open D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples
  (parameterAtDepth parameterAtDepth_mem depth_parameterAtDepth)

private def scaledNormalizedPoly {M : ℕ} (t : ℝ) (w : Fin M → ℝ) : ℝ[X] :=
  ∑ j : Fin M, monomial j ((normalizedPoly w).coeff j * t ^ (j.val + 1))

private lemma scaledNormalizedPoly_coeff {M : ℕ} (t : ℝ) (w : Fin M → ℝ) (j : Fin M) :
    (scaledNormalizedPoly t w).coeff j = (normalizedPoly w).coeff j * t ^ (j.val + 1) := by
  unfold scaledNormalizedPoly
  rw [finsetSum_coeff, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hn : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [coeff_monomial, hn, Ne.symm hn]
  · simp

private lemma scaledNormalizedPoly_natDegree_le {M : ℕ} (t : ℝ) (w : Fin M → ℝ) :
    (scaledNormalizedPoly t w).natDegree ≤ M - 1 := by
  unfold scaledNormalizedPoly
  refine natDegree_sum_le_of_forall_le Finset.univ _ ?_
  intro j _
  exact (natDegree_monomial_le _ _).trans (by have := j.isLt; omega)

private lemma scaledNormalizedPoly_eval {M : ℕ} (t x : ℝ) (w : Fin M → ℝ) :
    (scaledNormalizedPoly t w).eval x = t * (normalizedPoly w).eval (t * x) := by
  rw [normalizedPoly_eval]
  simp only [scaledNormalizedPoly, eval_finsetSum, eval_monomial, Fin.sum_univ_eq_sum_range,
    Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [normalizedPoly_coeff w (Finset.mem_range.mp hj), pow_succ, mul_pow]
  ring

private def scaledProfile {M : ℕ} (t : ℝ) (p : ℝ[X]) : ℝ[X] :=
  ∑ j : Fin M, monomial (j.val + 1) (p.coeff j / moment (j.val + 1) * t ^ (M - (j.val + 1)))

private lemma scaledProfile_coeff_succ {M : ℕ} (t : ℝ) (p : ℝ[X]) (j : Fin M) :
    (scaledProfile (M := M) t p).coeff (j.val + 1) =
      p.coeff j / moment (j.val + 1) * t ^ (M - (j.val + 1)) := by
  unfold scaledProfile
  rw [finsetSum_coeff, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hn : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [coeff_monomial, hn, Ne.symm hn]
  · simp

private lemma scaledProfile_natDegree_le {M : ℕ} (t : ℝ) (p : ℝ[X]) :
    (scaledProfile (M := M) t p).natDegree ≤ M := by
  unfold scaledProfile
  refine natDegree_sum_le_of_forall_le Finset.univ _ ?_
  intro j _
  exact (natDegree_monomial_le _ _).trans j.isLt

private lemma scaledProfile_scaledNormalizedPoly {M : ℕ} (t : ℝ) (w : Fin M → ℝ) :
    scaledProfile (M := M) t (scaledNormalizedPoly t w) = C (t ^ M) * profilePoly w := by
  ext j
  rcases j with _ | j
  · simp [scaledProfile, coeff_monomial, profilePoly_coeff_zero]
  by_cases hj : j < M
  · let i : Fin M := ⟨j, hj⟩
    change _ = (C (t ^ M) * profilePoly w).coeff (i.val + 1)
    rw [scaledProfile_coeff_succ, scaledNormalizedPoly_coeff, normalizedPoly_coeff w i.isLt,
      coeff_C_mul]
    have him := (moment_pos (Nat.succ_pos i.val)).ne'
    have hexp : i.val + 1 + (M - (i.val + 1)) = M :=
      Nat.add_sub_of_le (Nat.succ_le_of_lt i.isLt)
    calc
      _ = (profilePoly w).coeff (i.val + 1) *
          (t ^ (i.val + 1) * t ^ (M - (i.val + 1))) := by
            field_simp [him]
      _ = _ := by rw [← pow_add, hexp, mul_comm]
  · rw [coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt ((scaledProfile_natDegree_le t _).trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt ((profilePoly_degree w).trans_lt (by omega)), mul_zero]

private lemma parameter_one_add_ne_zero (r : ℝ) : 1 + parameterAtDepth r ≠ 0 := by
  have hs : 1 + Real.sqrt (1 - r) ≠ 0 := by positivity
  unfold parameterAtDepth
  field_simp [hs]
  norm_num

private lemma parameter_zero : parameterAtDepth 0 = 0 := by simp [parameterAtDepth]

private lemma depth_parameterAtDepth_of_Ioc {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    depth (parameterAtDepth r) = r := by
  rcases hr.2.lt_or_eq with hlt | rfl
  · exact depth_parameterAtDepth ⟨hr.1, hlt⟩
  · norm_num [parameterAtDepth, depth]

private def anchoredDepths {n : ℕ} (z : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ :=
  Fin.cases 0 z

private lemma anchoredDepths_injective {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hz : Function.Injective z) (hpos : ∀ i, 0 < z i) :
    Function.Injective (anchoredDepths z) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact ((hpos j).ne' hij.symm).elim
  | succ i =>
    cases j using Fin.cases with
    | zero => exact ((hpos i).ne' hij).elim
    | succ j => exact congrArg Fin.succ (hz hij)

private def samplingParameter {n : ℕ} (z : Fin (n + 1) → ℝ) (t : ℝ) (i : Fin (n + 2)) : ℝ :=
  parameterAtDepth (t * anchoredDepths z i)

private def observedSamples {n : ℕ} (z : Fin (n + 1) → ℝ) (t : ℝ) (w : Fin (n + 2) → ℝ) :
    Fin (n + 2) → ℝ :=
  fun i => multiplicityCoefficient (finiteMultiplicityWeights w) (samplingParameter z t i)

private def interpolationData {n : ℕ} (z : Fin (n + 1) → ℝ) (t : ℝ)
    (a : Fin (n + 2) → ℝ) : Fin (n + 2) → ℝ :=
  Fin.cases (t * a 0 / 4)
    (fun i => (a 0 - a i.succ) / ((1 + samplingParameter z t i.succ) * z i))

private lemma observedSamples_zero {n : ℕ} (z : Fin (n + 1) → ℝ) (t : ℝ)
    (w : Fin (n + 2) → ℝ) :
    observedSamples z t w 0 = 4 * Real.pi * (profilePoly w).coeff 1 := by
  simp [observedSamples, samplingParameter, anchoredDepths, parameter_zero, coefficient_eq_poly,
    depth]

private lemma interpolationData_observed {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hz : ∀ i, z i ∈ Ioc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (w : Fin (n + 2) → ℝ) (i : Fin (n + 2)) :
    interpolationData z t (observedSamples z t w) i =
      (scaledNormalizedPoly t w).eval (anchoredDepths z i) := by
  cases i using Fin.cases with
  | zero =>
    simp only [interpolationData, Fin.cases_zero, observedSamples_zero, anchoredDepths,
      scaledNormalizedPoly_eval, mul_zero, ← coeff_zero_eq_eval_zero]
    rw [normalizedPoly_coeff w (by omega : 0 < n + 2)]
    simp [moment]
    ring
  | succ i =>
    have hr : t * z i ∈ Ioc (0 : ℝ) 1 :=
      ⟨mul_pos ht.1 (hz i).1, (mul_le_mul_of_nonneg_right ht.2 (hz i).1.le).trans
        (by simpa only [one_mul] using (hz i).2)⟩
    have hd : depth (samplingParameter z t i.succ) = t * z i :=
      depth_parameterAtDepth_of_Ioc hr
    have hk : 1 + samplingParameter z t i.succ ≠ 0 := parameter_one_add_ne_zero _
    simp only [interpolationData, Fin.cases_succ, observedSamples_zero, scaledNormalizedPoly_eval,
      anchoredDepths]
    rw [show observedSamples z t w i.succ =
      multiplicityCoefficient (finiteMultiplicityWeights w) (samplingParameter z t i.succ) from rfl,
      coefficient_eq_poly, hd]
    apply (div_eq_iff (mul_ne_zero hk (hz i).1.ne')).2
    ring

private def recoveredWeight {n : ℕ} (z : Fin (n + 1) → ℝ) (t : ℝ)
    (a : Fin (n + 2) → ℝ) (i : Fin (n + 2)) : ℝ :=
  -((scaledProfile (M := n + 2) t (Lagrange.interpolate Finset.univ
      (anchoredDepths z) (interpolationData z t a))).comp (1 - X)).coeff (i.val + 1)

private lemma recoveredWeight_observed {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hz : ∀ i, z i ∈ Ioc (0 : ℝ) 1) (hinj : Function.Injective z)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (w : Fin (n + 2) → ℝ) (i : Fin (n + 2)) :
    recoveredWeight z t (observedSamples z t w) i = t ^ (n + 2) * w i := by
  have hv := (anchoredDepths_injective hinj fun j => (hz j).1).injOn
    (s := (Finset.univ : Finset (Fin (n + 2))) : Set (Fin (n + 2)))
  have hdeg : (scaledNormalizedPoly t w).degree < (Finset.univ : Finset (Fin (n + 2))).card := by
    apply (degree_le_natDegree (p := scaledNormalizedPoly t w)).trans_lt
    rw [Finset.card_univ, Fintype.card_fin, Nat.cast_withBot, WithBot.coe_lt_coe]
    have := scaledNormalizedPoly_natDegree_le t w
    omega
  have hp : scaledNormalizedPoly t w = Lagrange.interpolate Finset.univ (anchoredDepths z)
      (interpolationData z t (observedSamples z t w)) :=
    Lagrange.eq_interpolate_of_eval_eq _ hv hdeg
      (fun j _ => (interpolationData_observed hz ht w j).symm)
  rw [recoveredWeight, ← hp, scaledProfile_scaledNormalizedPoly, mul_comp, C_comp, coeff_C_mul,
    profilePoly_comp_coeff]
  ring

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability
