/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/CosinePair
   generality: G
   mirror-B: none(waiver:covered-by-universal-lp-hull-and-projection-gap-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Comparison of powered sum and difference costs by a positive cosine integral. -/

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cosine representation of real powers below two -/

namespace SimpleGraph.LpHullGap

open MeasureTheory Set

private noncomputable def kernel (q x t : ℝ) : ℝ := (1 - Real.cos (t * x)) * t ^ (-1 - q)

private theorem kernel_nonneg (q x t : ℝ) (ht : 0 ≤ t) : 0 ≤ kernel q x t :=
  mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (Real.rpow_nonneg ht _)

private theorem kernel_integrable {q : ℝ} (hq : 0 < q) (hq₂ : q < 2) (x : ℝ) :
    IntegrableOn (kernel q x) (Ioi 0) := by
  have measurable_kernel : Measurable (kernel q x) := by unfold kernel; fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)]
  apply IntegrableOn.union
  · have hp : IntegrableOn (fun t : ℝ => t ^ (1 - q)) (Ioc 0 1) := by
      exact (intervalIntegral.intervalIntegrable_rpow' (r := 1 - q) (by linarith)
        (a := 0) (b := 1)).1
    apply (hp.const_mul (x ^ 2 / 2)).mono' measurable_kernel.aestronglyMeasurable
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
    have ht₀ : 0 < t := ht.1
    rw [Real.norm_of_nonneg (kernel_nonneg q x t ht₀.le)]
    have hcos : 1 - Real.cos (t * x) ≤ (t * x) ^ 2 / 2 := by
      have hs := (sq_le_sq.mpr (Real.abs_sin_le_abs (x := t * x / 2)))
      rw [show t * x = 2 * (t * x / 2) by ring, Real.cos_two_mul_eq_one_sub]
      nlinarith only [hs]
    have hmul := mul_le_mul_of_nonneg_right hcos (Real.rpow_nonneg ht₀.le (-1 - q))
    change (1 - Real.cos (t * x)) * t ^ (-1 - q) ≤ _
    refine hmul.trans_eq ?_
    rw [show (t * x) ^ 2 / 2 * t ^ (-1 - q) = x ^ 2 / 2 * (t ^ (2 : ℝ) * t ^ (-1 - q)) by
      rw [Real.rpow_ofNat]; ring]
    rw [← Real.rpow_add ht₀, show (2 : ℝ) + (-1 - q) = 1 - q by ring]
  · have hp : IntegrableOn (fun t : ℝ => t ^ (-1 - q)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    apply (hp.const_mul 2).mono' measurable_kernel.aestronglyMeasurable
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht₀ : 0 ≤ t := zero_le_one.trans ht.le
    rw [Real.norm_of_nonneg (kernel_nonneg q x t ht₀)]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg ht₀ _)
    linarith only [Real.neg_one_le_cos (t * x)]

private theorem kernel_mass_pos {q : ℝ} (hq : 0 < q) (hq₂ : q < 2) :
    0 < ∫ t in Ioi (0 : ℝ), kernel q 1 t := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => kernel_nonneg q 1 t ht.le)
    (kernel_integrable hq hq₂ 1)]
  have hsub : Ioo (0 : ℝ) Real.pi ⊆ Function.support (kernel q 1) ∩ Ioi 0 := by
    intro t ht
    have hc : Real.cos t < 1 := by
      simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := t) le_rfl ht.2.le ht.1
    refine ⟨?_, ht.1⟩
    refine ne_of_gt (mul_pos ?_ (Real.rpow_pos_of_pos ht.1 _))
    simpa only [mul_one] using sub_pos.mpr hc
  have hvol : 0 < volume (Ioo (0 : ℝ) Real.pi) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by simpa using Real.pi_pos)
  exact hvol.trans_le (measure_mono hsub)

private theorem kernel_scale {q : ℝ} (hq : 0 < q) (x : ℝ) :
    (∫ t in Ioi (0 : ℝ), kernel q x t) =
      |x| ^ q * (∫ t in Ioi (0 : ℝ), kernel q 1 t) := by
  by_cases hx : x = 0
  · simp [hx, kernel, Real.zero_rpow hq.ne']
  have hx' : 0 < |x| := abs_pos.mpr hx
  have he (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      kernel q x t = |x| ^ (1 + q) * kernel q 1 (|x| * t) := by
    have hcos : Real.cos (t * x) = Real.cos (|x| * t) := by
      rw [mul_comm t x]
      by_cases h : 0 ≤ x
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg (lt_of_not_ge h), neg_mul, Real.cos_neg]
    unfold kernel
    rw [mul_one, hcos, Real.mul_rpow hx'.le ht.le]
    have hp : |x| ^ (1 + q) * |x| ^ (-1 - q) = 1 := by
      rw [← Real.rpow_add hx', show 1 + q + (-1 - q) = 0 by ring, Real.rpow_zero]
    calc
      _ = (|x| ^ (1 + q) * |x| ^ (-1 - q)) * ((1 - Real.cos (|x| * t)) * t ^ (-1 - q)) := by
        rw [hp, one_mul]
      _ = _ := by ring
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul,
    integral_comp_mul_left_Ioi (kernel q 1) 0 hx', mul_zero, smul_eq_mul, ← mul_assoc,
    Real.rpow_add hx', Real.rpow_one]
  field_simp [hx'.ne']

/-- The powered sum cost is at least the powered difference cost for a real
finite law. Only the condition `0 < q < 2` on the power is needed. -/
theorem sum_power_difference_le_sum_power_sum {ι : Type*} [Fintype ι]
    {q : ℝ} (hq : 0 < q) (hq₂ : q < 2) (w u : ι → ℝ) :
    (∑ i, ∑ j, w i * w j * |u i - u j| ^ q) ≤
      ∑ i, ∑ j, w i * w j * |u i + u j| ^ q := by
  have hpos := kernel_mass_pos hq hq₂
  apply (mul_le_mul_iff_left₀ hpos).mp
  simp only [Finset.sum_mul, mul_assoc, ← kernel_scale hq]
  have hIntegral (v : ι → ι → ℝ) :
      (∑ i, ∑ j, w i * w j * ∫ t in Ioi (0 : ℝ), kernel q (v i j) t) =
        ∫ t in Ioi (0 : ℝ), ∑ i, ∑ j, w i * w j * kernel q (v i j) t := by
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum]
      · exact Finset.sum_congr rfl fun j _ => (integral_const_mul (w i * w j) _).symm
      · exact fun j _ => (kernel_integrable hq hq₂ _).const_mul _
    · exact fun i _ => integrable_finsetSum _ fun j _ => (kernel_integrable hq hq₂ _).const_mul _
  simp only [← mul_assoc]
  rw [hIntegral (fun i j => u i - u j), hIntegral (fun i j => u i + u j)]
  have hint (v : ι → ι → ℝ) : IntegrableOn
      (fun t => ∑ i, ∑ j, w i * w j * kernel q (v i j) t) (Ioi (0 : ℝ)) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (kernel_integrable hq hq₂ _).const_mul _
  apply setIntegral_mono_on (hint fun i j => u i - u j) (hint fun i j => u i + u j) measurableSet_Ioi
  intro t ht
  have he (i j : ι) : w i * w j * kernel q (u i + u j) t -
      w i * w j * kernel q (u i - u j) t =
      (2 * t ^ (-1 - q)) * ((w i * Real.sin (t * u i)) * (w j * Real.sin (t * u j))) := by
    unfold kernel
    rw [mul_add, mul_sub, Real.cos_add, Real.cos_sub]
    ring
  apply sub_nonneg.mp
  simp only [← Finset.sum_sub_distrib, he]
  let f (i : ι) := w i * Real.sin (t * u i)
  have hf : (∑ i, ∑ j, (2 * t ^ (-1 - q)) * (f i * f j)) =
      (2 * t ^ (-1 - q)) * (∑ i, f i) ^ 2 := by
    rw [pow_two, Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
  rw [hf]
  exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg ht.le _)) (sq_nonneg _)

end SimpleGraph.LpHullGap
