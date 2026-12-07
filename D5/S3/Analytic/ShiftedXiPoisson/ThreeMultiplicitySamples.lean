/- GID: D5/S3/Analytic/ShiftedXiPoisson/ThreeMultiplicitySamples
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/ThreeMultiplicitySamples
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.NonsingularInverse]
   utility: none
   digest: Classify recovery from three Nyman coefficient samples. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The full-line deficit yields a factored determinant for three coefficient samples. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped BigOperators

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.ThreeMultiplicitySamples

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples (finiteMultiplicityWeights)
open D5.S3.Analytic.ShiftedXiPoisson.MultiplicityAbelComposition (multiplicityProfile)
open D5.S3.Analytic.ShiftedXiPoisson.MultiplicityInversion (multiplicityCoefficient)

private lemma weight_sum_three (w : Fin 3 → ℝ) (f : ℕ → ℝ) :
    (∑' n, finiteMultiplicityWeights w n * f n) =
      w 0 * f 0 + w 1 * f 1 + w 2 * f 2 := by
  rw [tsum_eq_sum (s := Finset.range 3)]
  · norm_num [Finset.sum_range_succ, finiteMultiplicityWeights]
  · intro n hn
    simp [finiteMultiplicityWeights, show ¬ n < 3 by simpa using hn]

private lemma profile_three (w : Fin 3 → ℝ) (y : ℝ) :
    multiplicityProfile (finiteMultiplicityWeights w) y =
      (w 0 + 2*w 1 + 3*w 2)*y - (w 1 + 3*w 2)*y^2 + w 2*y^3 := by
  rw [multiplicityProfile, weight_sum_three]
  norm_num
  ring

private def moment (j : ℕ) := ∫ u : ℝ, ((1 + u^2)⁻¹)^j

private lemma moment_integrable {j : ℕ} (hj : 1 ≤ j) :
    Integrable (fun u : ℝ => ((1 + u^2)⁻¹)^j) := by
  refine integrable_inv_one_add_sq.mono' (by fun_prop) ?_
  filter_upwards [] with u
  have h₀ : 0 ≤ (1 + u^2 : ℝ)⁻¹ := by positivity
  have h₁ : (1 + u^2 : ℝ)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    nlinarith [sq_nonneg u]
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h₀ _)]
  simpa only [pow_one] using pow_le_pow_of_le_one h₀ h₁ hj

private lemma moment_pos {j : ℕ} (hj : 1 ≤ j) : 0 < moment j := by
  refine (integral_pos_iff_support_of_nonneg (fun u => by positivity) (moment_integrable hj)).2 ?_
  have h : Function.support (fun u : ℝ => ((1 + u^2)⁻¹)^j) = univ := by
    ext u
    simp only [Function.mem_support, mem_univ, iff_true]
    positivity
  rw [h]
  simp

private lemma integral_profile_three (w : Fin 3 → ℝ) (r : ℝ) :
    (∫ u : ℝ, multiplicityProfile (finiteMultiplicityWeights w) (r / (1+u^2))) =
      (w 0 + 2*w 1 + 3*w 2)*r*moment 1 - (w 1 + 3*w 2)*r^2*moment 2 +
        w 2*r^3*moment 3 := by
  have h (u : ℝ) :
      multiplicityProfile (finiteMultiplicityWeights w) (r / (1+u^2)) =
        ((w 0 + 2*w 1 + 3*w 2)*r) * ((1+u^2)⁻¹)^1 -
        ((w 1 + 3*w 2)*r^2) * ((1+u^2)⁻¹)^2 +
        (w 2*r^3) * ((1+u^2)⁻¹)^3 := by
    rw [profile_three, div_eq_mul_inv]
    ring
  simp_rw [h]
  have h₁ := (moment_integrable (j := 1) (by decide)).const_mul ((w 0 + 2*w 1 + 3*w 2)*r)
  have h₂ := (moment_integrable (j := 2) (by decide)).const_mul ((w 1 + 3*w 2)*r^2)
  have h₃ := (moment_integrable (j := 3) (by decide)).const_mul (w 2*r^3)
  erw [integral_add (h₁.sub h₂) h₃, integral_sub h₁ h₂]
  simp only [integral_const_mul, moment]

private def scaledSample (k : ℝ) : ℝ := k / (1 + k)

private lemma scaledSample_strict : StrictMonoOn scaledSample (Ici (0 : ℝ)) := by
  intro k hk l hl hkl
  unfold scaledSample
  exact (div_lt_div_iff₀ (by simpa using add_pos_of_pos_of_nonneg zero_lt_one hk)
    (by simpa using add_pos_of_pos_of_nonneg zero_lt_one hl)).2 (by nlinarith)

private def observationRow (t : ℝ) : Fin 3 → ℝ :=
  ![4 * Real.pi, 8 * Real.pi + 16 * moment 2 * t^2,
    12 * Real.pi + 48 * moment 2 * t^2 - 64 * moment 3 * t^3 * (1 - t)]

private def observationMatrix (k : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i => observationRow (scaledSample (k i))


private lemma sample_norm_eq (w : Fin 3 → ℝ) (k : ℝ) (hk : 0 ≤ k) :
    multiplicityCoefficient (finiteMultiplicityWeights w) k =
      (1 - scaledSample k) * (observationRow (scaledSample k) ⬝ᵥ w) := by
  have hm : moment 1 = Real.pi := by simp [moment]
  have hden : 1 + k ≠ 0 := by positivity
  have hs : (∑' n : ℕ, (n + 1 : ℝ) * finiteMultiplicityWeights w n) =
      w 0 + 2*w 1 + 3*w 2 := by
    simpa only [Nat.cast_zero, zero_add, one_mul, Nat.cast_one, Nat.cast_ofNat,
      show (1 + 1 : ℝ) = 2 by norm_num, show (2 + 1 : ℝ) = 3 by norm_num,
      mul_comm] using weight_sum_three w (fun n => (n : ℝ) + 1)
  rw [multiplicityCoefficient, hs, integral_profile_three, hm]
  norm_num [observationRow, dotProduct, Fin.sum_univ_three, scaledSample]
  field_simp
  ring

private lemma observation_det (k : Fin 3 → ℝ) :
    let a := scaledSample (k 0)
    let b := scaledSample (k 1)
    let c := scaledSample (k 2)
    (observationMatrix k).det =
      -(4096 * Real.pi * moment 2 * moment 3) * (b - a) * (c - a) * (c - b) *
        (a*b + a*c + b*c - (a+b)*(a+c)*(b+c)) := by
  simp [observationMatrix, Matrix.det_fin_three, observationRow]
  ring

private lemma nonneg_parts_sub {M : ℕ} (d : Fin M → ℝ) :
    (fun i => max (d i) 0) - (fun i => max (-d i) 0) = d := by
  funext i
  exact max_zero_sub_eq_self (d i)

/-- The three exact samples determine all nonnegative weights on multiplicities
one through three precisely off the singular locus of the rescaled observation matrix. -/
theorem three_samples_distinguish_iff (k : Fin 3 → ℝ) (hk : ∀ i, 0 ≤ k i)
    (hmono : StrictMono k) :
    (∀ w v : Fin 3 → ℝ, (∀ i, 0 ≤ w i) → (∀ i, 0 ≤ v i) →
      (∀ i, multiplicityCoefficient (finiteMultiplicityWeights w) (k i) =
        multiplicityCoefficient (finiteMultiplicityWeights v) (k i)) → w = v) ↔
    let a := k 0 / (1 + k 0)
    let b := k 1 / (1 + k 1)
    let c := k 2 / (1 + k 2)
    a*b + a*c + b*c ≠ (a+b)*(a+c)*(b+c) := by
  let A := observationMatrix k
  change _ ↔ scaledSample (k 0) * scaledSample (k 1) +
    scaledSample (k 0) * scaledSample (k 2) + scaledSample (k 1) * scaledSample (k 2) ≠ _
  have hscaled : StrictMono (scaledSample ∘ k) := fun i j hij =>
    scaledSample_strict (hk i) (hk j) (hmono hij)
  have h01 : scaledSample (k 1) - scaledSample (k 0) ≠ 0 :=
    (sub_pos.mpr (hscaled (show (0 : Fin 3) < 1 by decide))).ne'
  have h02 : scaledSample (k 2) - scaledSample (k 0) ≠ 0 :=
    (sub_pos.mpr (hscaled (show (0 : Fin 3) < 2 by decide))).ne'
  have h12 : scaledSample (k 2) - scaledSample (k 1) ≠ 0 :=
    (sub_pos.mpr (hscaled (show (1 : Fin 3) < 2 by decide))).ne'
  have hrow (i : Fin 3) : 1 - scaledSample (k i) ≠ 0 := by
    have hd : 1 + k i ≠ 0 := by have := hk i; positivity
    unfold scaledSample
    rw [ne_eq, sub_eq_zero, eq_div_iff hd]
    ring_nf
    linarith
  have hread (w v : Fin 3 → ℝ) :
      (∀ i, multiplicityCoefficient (finiteMultiplicityWeights w) (k i) =
        multiplicityCoefficient (finiteMultiplicityWeights v) (k i)) ↔
      A.mulVec w = A.mulVec v := by
    simp_rw [sample_norm_eq _ _ (hk _)]
    constructor
    · intro h
      funext i
      exact mul_left_cancel₀ (hrow i) (h i)
    · intro h i
      exact congrArg ((1 - scaledSample (k i)) * ·) (congrFun h i)
  have hdet : A.det ≠ 0 ↔
      scaledSample (k 0) * scaledSample (k 1) +
      scaledSample (k 0) * scaledSample (k 2) + scaledSample (k 1) * scaledSample (k 2) ≠
      (scaledSample (k 0) + scaledSample (k 1)) *
      (scaledSample (k 0) + scaledSample (k 2)) *
      (scaledSample (k 1) + scaledSample (k 2)) := by
    simp [A, observation_det, Real.pi_ne_zero,
      (moment_pos (show 1 ≤ (2 : ℕ) by decide)).ne',
      (moment_pos (show 1 ≤ (3 : ℕ) by decide)).ne', h01, h02, h12, sub_ne_zero]
  constructor
  · intro h
    have hinj : Function.Injective A.mulVec := by
      intro x y hxy
      let w (i : Fin 3) : ℝ := max ((x - y) i) 0
      let v (i : Fin 3) : ℝ := max (-(x - y) i) 0
      have hd : w - v = x - y := nonneg_parts_sub (x - y)
      have hm : A.mulVec w = A.mulVec v := sub_eq_zero.mp (by
        rw [← Matrix.mulVec_sub, hd, Matrix.mulVec_sub, hxy, sub_self])
      have heq := h w v (fun i => le_max_right _ _) (fun i => le_max_right _ _)
        ((hread w v).mpr hm)
      rw [heq, sub_self] at hd
      exact sub_eq_zero.mp hd.symm
    exact hdet.mp (isUnit_iff_ne_zero.mp
      ((Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)))
  · intro h w v _ _ heq
    exact Matrix.mulVec_injective_of_det_ne_zero (hdet.mpr h) ((hread w v).mp heq)

end D5.S3.Analytic.ShiftedXiPoisson.ThreeMultiplicitySamples
