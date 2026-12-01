import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# A continuum log-count with large negative tail mass

The construction follows the supplied oscillatory log-count proof. The count is
strictly increasing on `[1, ∞)` and is asymptotic to the identity. Its actual
integrated tail has the prescribed logarithmic signed mean up to a bounded
endpoint term, alongside polynomial negative mass.
-/

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace DraftOscillatoryCount

def phase (x : ℝ) : ℝ := x ^ (1 / 6 : ℝ)

def count (x : ℝ) : ℝ :=
  x - x ^ (1 / 2 : ℝ) +
    (1 / 3 : ℝ) * x ^ (2 / 3 : ℝ) * Real.sin (phase x) -
    (1 / 6 : ℝ) * x ^ (5 / 6 : ℝ) * Real.cos (phase x)

def countSlope (x : ℝ) : ℝ :=
  1 - (1 / 2 : ℝ) * x ^ (-1 / 2 : ℝ) +
    (2 / 9 : ℝ) * x ^ (-1 / 3 : ℝ) * Real.sin (phase x) -
    (1 / 12 : ℝ) * x ^ (-1 / 6 : ℝ) * Real.cos (phase x) +
    (1 / 36 : ℝ) * Real.sin (phase x)

def tailKernel (x : ℝ) : ℝ := (count x - x) / x ^ 2

def integratedTail (x : ℝ) : ℝ := ∫ t in Ioi x, tailKernel t

def modelTail (x : ℝ) : ℝ :=
  -2 * x ^ (-1 / 2 : ℝ) + x ^ (-1 / 3 : ℝ) * Real.sin (phase x)

private lemma hasDerivAt_power {x : ℝ} (hx : 0 < x) (p e : ℝ) (he : p - 1 = e) :
    HasDerivAt (fun y : ℝ => y ^ p) (p * x ^ e) x := by
  rw [← he]
  exact Real.hasDerivAt_rpow_const (Or.inl hx.ne')

private lemma rpow_product {x p r s : ℝ} (hx : 0 < x) (h : p + r = s) :
    x ^ p * x ^ r = x ^ s := by
  rw [← Real.rpow_add hx, h]

private lemma rpow_div_sq {x p e : ℝ} (hx : 0 < x) (he : p - 2 = e) :
    x ^ p / x ^ 2 = x ^ e := by
  rw [← Real.rpow_two, ← Real.rpow_sub hx, he]

private lemma hasDerivAt_phase {x : ℝ} (hx : 0 < x) :
    HasDerivAt phase ((1 / 6 : ℝ) * x ^ (-5 / 6 : ℝ)) x :=
  hasDerivAt_power hx (1 / 6) (-5 / 6) (by norm_num)

theorem hasDerivAt_count {x : ℝ} (hx : 0 < x) : HasDerivAt count (countSlope x) x := by
  have hhalf := hasDerivAt_power hx (1 / 2) (-1 / 2) (by norm_num)
  have htwo := hasDerivAt_power hx (2 / 3) (-1 / 3) (by norm_num)
  have hfive := hasDerivAt_power hx (5 / 6) (-1 / 6) (by norm_num)
  have hu := hasDerivAt_phase hx
  have h := (((hasDerivAt_id x).sub hhalf).add ((htwo.mul hu.sin).const_mul (1 / 3))).sub
    ((hfive.mul hu.cos).const_mul (1 / 6))
  have heq :
      ((id - (fun y : ℝ => y ^ (1 / 2 : ℝ))) +
        (fun y => (1 / 3 : ℝ) * ((fun y : ℝ => y ^ (2 / 3 : ℝ)) *
          (fun y => Real.sin (phase y))) y)) -
        (fun y => (1 / 6 : ℝ) * ((fun y : ℝ => y ^ (5 / 6 : ℝ)) *
          (fun y => Real.cos (phase y))) y) = count := by
    funext y
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, id_eq, count]
    ring
  rw [heq] at h
  refine h.congr_deriv ?_
  have hcos := rpow_product hx (show (2 / 3 : ℝ) + (-5 / 6) = -1 / 6 by norm_num)
  have hsin : x ^ (5 / 6 : ℝ) * x ^ (-5 / 6 : ℝ) = 1 := by
    rw [rpow_product hx (show (5 / 6 : ℝ) + (-5 / 6) = 0 by norm_num), Real.rpow_zero]
  unfold countSlope
  linear_combination (1 / 18 : ℝ) * Real.cos (phase x) * hcos +
    (1 / 36 : ℝ) * Real.sin (phase x) * hsin

private lemma rpow_le_one {x e : ℝ} (hx : 1 ≤ x) (he : e ≤ 0) : x ^ e ≤ 1 := by
  simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hx he

theorem countSlope_bounds {x : ℝ} (hx : 1 ≤ x) :
    (1 / 6 : ℝ) ≤ countSlope x ∧ countSlope x ≤ 4 / 3 := by
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have hhalf := rpow_le_one hx (show (-1 / 2 : ℝ) ≤ 0 by norm_num)
  have hhalf₀ := Real.rpow_nonneg hx₀ (-1 / 2)
  have hthird := rpow_le_one hx (show (-1 / 3 : ℝ) ≤ 0 by norm_num)
  have hthird₀ := Real.rpow_nonneg hx₀ (-1 / 3)
  have hsixth := rpow_le_one hx (show (-1 / 6 : ℝ) ≤ 0 by norm_num)
  have hsixth₀ := Real.rpow_nonneg hx₀ (-1 / 6)
  have hsinLower := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin (phase x)) hthird₀
  have hsinUpper := mul_le_mul_of_nonneg_left (Real.sin_le_one (phase x)) hthird₀
  have hcosLower := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (phase x)) hsixth₀
  have hcosUpper := mul_le_mul_of_nonneg_left (Real.cos_le_one (phase x)) hsixth₀
  unfold countSlope
  constructor
  · linarith only [hhalf, hthird, hsixth, hsinLower, hcosUpper, Real.neg_one_le_sin (phase x)]
  · linarith only [hhalf₀, hthird, hsixth, hsinUpper, hcosLower, Real.sin_le_one (phase x)]

theorem strictMonoOn_count : StrictMonoOn count (Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici (1 : ℝ))
  · intro x hx
    exact (hasDerivAt_count (zero_lt_one.trans_le (mem_Ici.mp hx))).continuousAt.continuousWithinAt
  · intro x hx
    have hx₁ : 1 ≤ x := mem_Ici.mp (interior_subset hx)
    rw [(hasDerivAt_count (zero_lt_one.trans_le hx₁)).deriv]
    exact (by norm_num : (0 : ℝ) < 1 / 6).trans_le (countSlope_bounds hx₁).1

theorem count_pos {x : ℝ} (hx : 1 ≤ x) : 0 < count x := by
  have h₁ : 0 < count 1 := by
    have hs := Real.sin_gt_sub_cube (x := 1) zero_lt_one
    have hc := Real.cos_le_one (1 : ℝ)
    simp only [count, phase, Real.one_rpow]
    linarith only [hs, hc]
  have hm : count 1 ≤ count x :=
    strictMonoOn_count.monotoneOn self_mem_Ici (mem_Ici.mpr hx) hx
  exact h₁.trans_le hm

theorem count_error {x : ℝ} (hx : 1 ≤ x) :
    |count x - x| ≤ (3 / 2 : ℝ) * x ^ (5 / 6 : ℝ) := by
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have hhalf : x ^ (1 / 2 : ℝ) ≤ x ^ (5 / 6 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have htwo : x ^ (2 / 3 : ℝ) ≤ x ^ (5 / 6 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hs : |x ^ (2 / 3 : ℝ) * Real.sin (phase x)| ≤ x ^ (5 / 6 : ℝ) := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hx₀ (2 / 3))]
    exact (mul_le_of_le_one_right (Real.rpow_nonneg hx₀ _) (Real.abs_sin_le_one _)).trans htwo
  have hc : |x ^ (5 / 6 : ℝ) * Real.cos (phase x)| ≤ x ^ (5 / 6 : ℝ) := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hx₀ (5 / 6))]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hx₀ _) (Real.abs_cos_le_one _)
  have habs := abs_add_le
    (-x ^ (1 / 2 : ℝ) + (1 / 3 : ℝ) * (x ^ (2 / 3 : ℝ) * Real.sin (phase x)))
    (-(1 / 6 : ℝ) * (x ^ (5 / 6 : ℝ) * Real.cos (phase x)))
  have hsum := abs_add_le (-x ^ (1 / 2 : ℝ))
    ((1 / 3 : ℝ) * (x ^ (2 / 3 : ℝ) * Real.sin (phase x)))
  rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg hx₀ (1 / 2)), abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)] at hsum
  have hterm :
      |-(1 / 6 : ℝ) * (x ^ (5 / 6 : ℝ) * Real.cos (phase x))| =
        (1 / 6 : ℝ) * |x ^ (5 / 6 : ℝ) * Real.cos (phase x)| := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
  rw [hterm] at habs
  rw [show count x - x =
    (-x ^ (1 / 2 : ℝ) + (1 / 3 : ℝ) * (x ^ (2 / 3 : ℝ) * Real.sin (phase x))) +
    (-(1 / 6 : ℝ) * (x ^ (5 / 6 : ℝ) * Real.cos (phase x))) by
      unfold count
      ring]
  linarith only [habs, hsum, hhalf, hs, hc]

private lemma tendsto_rpow_zero {p : ℝ} (hp : p < 0) :
    Tendsto (fun x : ℝ => x ^ p) atTop (𝓝 0) := by
  simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hp)

theorem count_pnt : Tendsto (fun x : ℝ => count x / x) atTop (𝓝 1) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  refine squeeze_zero' (g := fun x : ℝ => (3 / 2 : ℝ) * x ^ (-1 / 6 : ℝ))
    (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx₀ : 0 < x := zero_lt_one.trans_le hx
    have hpow : x ^ (5 / 6 : ℝ) / x = x ^ (-1 / 6 : ℝ) := by
      rw [← Real.rpow_sub_one hx₀.ne', show (5 / 6 : ℝ) - 1 = -1 / 6 by norm_num]
    have hratio : count x / x - 1 = (count x - x) / x := by
      rw [sub_div, div_self hx₀.ne']
    rw [Real.norm_eq_abs, hratio, abs_div, abs_of_pos hx₀]
    calc
      _ ≤ ((3 / 2 : ℝ) * x ^ (5 / 6 : ℝ)) / x :=
        div_le_div_of_nonneg_right (count_error hx) hx₀.le
      _ = (3 / 2 : ℝ) * x ^ (-1 / 6 : ℝ) := by rw [mul_div_assoc, hpow]
  · simpa only [mul_zero] using (tendsto_rpow_zero (by norm_num : (-1 / 6 : ℝ) < 0)).const_mul
      (3 / 2 : ℝ)

private lemma tailKernel_formula {x : ℝ} (hx : 0 < x) :
    tailKernel x = -x ^ (-3 / 2 : ℝ) +
      (1 / 3 : ℝ) * x ^ (-4 / 3 : ℝ) * Real.sin (phase x) -
      (1 / 6 : ℝ) * x ^ (-7 / 6 : ℝ) * Real.cos (phase x) := by
  calc
    tailKernel x =
        -(x ^ (1 / 2 : ℝ) / x ^ 2) +
        (1 / 3 : ℝ) * (x ^ (2 / 3 : ℝ) / x ^ 2) * Real.sin (phase x) -
        (1 / 6 : ℝ) * (x ^ (5 / 6 : ℝ) / x ^ 2) * Real.cos (phase x) := by
          unfold tailKernel count
          simp only [div_eq_mul_inv]
          ring
    _ = _ := by
      rw [rpow_div_sq hx (show (1 / 2 : ℝ) - 2 = -3 / 2 by norm_num),
        rpow_div_sq hx (show (2 / 3 : ℝ) - 2 = -4 / 3 by norm_num),
        rpow_div_sq hx (show (5 / 6 : ℝ) - 2 = -7 / 6 by norm_num)]

private lemma hasDerivAt_modelTail {x : ℝ} (hx : 0 < x) :
    HasDerivAt modelTail (-tailKernel x) x := by
  have hhalf := hasDerivAt_power hx (-1 / 2) (-3 / 2) (by norm_num)
  have hthird := hasDerivAt_power hx (-1 / 3) (-4 / 3) (by norm_num)
  have hu := hasDerivAt_phase hx
  have h := (hhalf.const_mul (-2)).add (hthird.mul hu.sin)
  refine h.congr_deriv ?_
  rw [tailKernel_formula hx]
  have hcos := rpow_product hx (show (-1 / 3 : ℝ) + (-5 / 6) = -7 / 6 by norm_num)
  linear_combination (1 / 6 : ℝ) * Real.cos (phase x) * hcos

private lemma modelTail_tendsto_zero : Tendsto modelTail atTop (𝓝 0) := by
  have hhalf := (tendsto_rpow_zero (by norm_num : (-1 / 2 : ℝ) < 0)).const_mul (-2 : ℝ)
  have hsin : Tendsto (fun x : ℝ => x ^ (-1 / 3 : ℝ) * Real.sin (phase x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_rpow_zero (by norm_num : (-1 / 3 : ℝ) < 0))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx (-1 / 3))]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hx _) (Real.abs_sin_le_one _)
  have heq : (fun x : ℝ => -2 * x ^ (-1 / 2 : ℝ) +
      x ^ (-1 / 3 : ℝ) * Real.sin (phase x)) = modelTail := rfl
  simpa only [mul_zero, zero_add, heq] using hhalf.add hsin

theorem integrableOn_tailKernel {x : ℝ} (hx : 1 ≤ x) : IntegrableOn tailKernel (Ioi x) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hc : ContinuousOn count (Ioi x) := by
    intro t ht
    exact (hasDerivAt_count (hx₀.trans (mem_Ioi.mp ht))).continuousAt.continuousWithinAt
  have hk : ContinuousOn tailKernel (Ioi x) :=
    (hc.sub continuousOn_id).div (continuousOn_id.pow 2) (fun t ht =>
      pow_ne_zero 2 (hx₀.trans (mem_Ioi.mp ht)).ne')
  have hmajor : IntegrableOn (fun t : ℝ => (3 / 2 : ℝ) * t ^ (-7 / 6 : ℝ)) (Ioi x) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-7 / 6 : ℝ) < -1) hx₀).const_mul (3 / 2)
  refine hmajor.mono' (hk.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi x) measurableSet_Ioi] with t ht
  have ht₀ : 0 < t := hx₀.trans (mem_Ioi.mp ht)
  rw [Real.norm_eq_abs, tailKernel, abs_div, abs_of_nonneg (sq_nonneg t)]
  calc
    _ ≤ ((3 / 2 : ℝ) * t ^ (5 / 6 : ℝ)) / t ^ 2 :=
      div_le_div_of_nonneg_right (count_error (hx.trans (mem_Ioi.mp ht).le)) (sq_nonneg t)
    _ = _ := by
      rw [mul_div_assoc, rpow_div_sq ht₀ (show (5 / 6 : ℝ) - 2 = -7 / 6 by norm_num)]

theorem integratedTail_eq {x : ℝ} (hx : 1 ≤ x) : integratedTail x = modelTail x := by
  have hd (t : ℝ) (ht : t ∈ Ici x) :
      HasDerivAt (fun y => -modelTail y) (tailKernel t) t := by
    have ht₀ : 0 < t := zero_lt_one.trans_le (hx.trans (mem_Ici.mp ht))
    have heq : (-modelTail) = (fun y => -modelTail y) := rfl
    simpa only [neg_neg, heq] using (hasDerivAt_modelTail ht₀).neg
  simpa only [integratedTail, neg_zero, zero_sub, neg_neg] using
    integral_Ioi_of_hasDerivAt_of_tendsto' hd (integrableOn_tailKernel hx) modelTail_tendsto_zero.neg

def signedMass (A B : ℝ) : ℝ := ∫ x in A..B, integratedTail x / Real.sqrt x

def negativeMass (A B : ℝ) : ℝ := ∫ x in A..B, max (-integratedTail x) 0 / Real.sqrt x

private lemma continuousOn_integratedTail : ContinuousOn integratedTail (Ici 1) := by
  have hc : ContinuousOn modelTail (Ici 1) := by
    intro x hx
    exact (hasDerivAt_modelTail (zero_lt_one.trans_le (mem_Ici.mp hx))).continuousAt.continuousWithinAt
  exact hc.congr (fun _ hx => integratedTail_eq (mem_Ici.mp hx))

private lemma interval_subset_tailDomain {A B : ℝ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    uIcc A B ⊆ Ici 1 := by
  rw [uIcc_of_le hAB]
  exact fun _ hx => mem_Ici.mpr (hA.trans (mem_Icc.mp hx).1)

private def signedPrimitive (x : ℝ) : ℝ := -2 * Real.log x - 6 * Real.cos (phase x)

private lemma modelTail_div_sqrt {x : ℝ} (hx : 0 < x) :
    modelTail x / Real.sqrt x = -2 * x⁻¹ + x ^ (-5 / 6 : ℝ) * Real.sin (phase x) := by
  have hfirst : x ^ (-1 / 2 : ℝ) / x ^ (1 / 2 : ℝ) = x⁻¹ := by
    rw [← Real.rpow_sub hx, show (-1 / 2 : ℝ) - 1 / 2 = -(1 : ℝ) by norm_num,
      Real.rpow_neg hx.le, Real.rpow_one]
  have hsecond : x ^ (-1 / 3 : ℝ) / x ^ (1 / 2 : ℝ) = x ^ (-5 / 6 : ℝ) := by
    rw [← Real.rpow_sub hx, show (-1 / 3 : ℝ) - 1 / 2 = -5 / 6 by norm_num]
  rw [Real.sqrt_eq_rpow]
  calc
    modelTail x / x ^ (1 / 2 : ℝ) =
        -2 * (x ^ (-1 / 2 : ℝ) / x ^ (1 / 2 : ℝ)) +
        (x ^ (-1 / 3 : ℝ) / x ^ (1 / 2 : ℝ)) * Real.sin (phase x) := by
          unfold modelTail
          simp only [div_eq_mul_inv]
          ring
    _ = _ := by rw [hfirst, hsecond]

private lemma hasDerivAt_signedPrimitive {x : ℝ} (hx : 0 < x) :
    HasDerivAt signedPrimitive (modelTail x / Real.sqrt x) x := by
  have h := ((Real.hasDerivAt_log hx.ne').const_mul (-2)).sub
    ((hasDerivAt_phase hx).cos.const_mul 6)
  refine h.congr_deriv ?_
  rw [modelTail_div_sqrt hx]
  ring

theorem signedMass_eq {A B : ℝ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    signedMass A B = -2 * Real.log (B / A) +
      6 * (Real.cos (phase A) - Real.cos (phase B)) := by
  have hsub := interval_subset_tailDomain hA hAB
  have hc : ContinuousOn (fun x => integratedTail x / Real.sqrt x) (uIcc A B) :=
    (continuousOn_integratedTail.mono hsub).div (Real.continuous_sqrt.continuousOn)
      (fun x hx => (Real.sqrt_pos.2 (zero_lt_one.trans_le (mem_Ici.mp (hsub hx)))).ne')
  have hFTC : signedMass A B = signedPrimitive B - signedPrimitive A := by
    unfold signedMass
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hc.intervalIntegrable
    intro x hx
    have hx₁ := mem_Ici.mp (hsub hx)
    rw [integratedTail_eq hx₁]
    exact hasDerivAt_signedPrimitive (zero_lt_one.trans_le hx₁)
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hB₀ : 0 < B := hA₀.trans_le hAB
  rw [hFTC, Real.log_div hB₀.ne' hA₀.ne']
  unfold signedPrimitive
  ring

theorem signedMass_bound {A B : ℝ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    |signedMass A B + 2 * Real.log (B / A)| ≤ 12 := by
  rw [signedMass_eq hA hAB]
  apply abs_le.mpr
  constructor <;> linarith only [Real.neg_one_le_cos (phase A), Real.cos_le_one (phase A),
    Real.neg_one_le_cos (phase B), Real.cos_le_one (phase B)]

private def lowerDensity (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * x ^ (-5 / 6 : ℝ) * (Real.sin (phase x) ^ 2 - Real.sin (phase x))

private def lowerPrimitive (x : ℝ) : ℝ :=
  (3 / 2 : ℝ) * phase x - (3 / 4 : ℝ) * Real.sin (2 * phase x) + 3 * Real.cos (phase x)

private lemma hasDerivAt_lowerPrimitive {x : ℝ} (hx : 0 < x) :
    HasDerivAt lowerPrimitive (lowerDensity x) x := by
  have hu := hasDerivAt_phase hx
  have h := ((hu.const_mul (3 / 2)).sub ((hu.const_mul 2).sin.const_mul (3 / 4))).add
    (hu.cos.const_mul 3)
  refine h.congr_deriv ?_
  unfold lowerDensity
  rw [Real.sin_sq_eq_half_sub]
  ring

private lemma lowerDensity_le {x : ℝ} (hx : 1 ≤ x) :
    lowerDensity x ≤ max (-integratedTail x) 0 / Real.sqrt x := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hsqrt := Real.sqrt_pos.2 hx₀
  rw [integratedTail_eq hx]
  let s := Real.sin (phase x)
  have hsUpper : s ≤ 1 := Real.sin_le_one (phase x)
  have hsLower : -1 ≤ s := Real.neg_one_le_sin (phase x)
  have hweight : 0 ≤ (1 / 2 : ℝ) * x ^ (-5 / 6 : ℝ) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg hx₀.le _)
  change (1 / 2 : ℝ) * x ^ (-5 / 6 : ℝ) * (s ^ 2 - s) ≤
    max (-modelTail x) 0 / Real.sqrt x
  by_cases hs : 0 ≤ s
  · have hsFactor := mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr hsUpper)
    have hsSquare : s ^ 2 - s ≤ 0 := by nlinarith only [hsFactor]
    exact (mul_nonpos_of_nonneg_of_nonpos hweight hsSquare).trans
      (div_nonneg (le_max_right _ _) hsqrt.le)
  · have hsFactor := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hs)
      (show 0 ≤ s + 1 by linarith only [hsLower])
    have hsSquare : s ^ 2 - s ≤ -2 * s := by nlinarith only [hsFactor]
    have hratio : x ^ (-1 / 3 : ℝ) / x ^ (1 / 2 : ℝ) = x ^ (-5 / 6 : ℝ) := by
      rw [← Real.rpow_sub hx₀, show (-1 / 3 : ℝ) - 1 / 2 = -5 / 6 by norm_num]
    have htail : -(x ^ (-1 / 3 : ℝ) * s) ≤ max (-modelTail x) 0 := by
      apply le_trans ?_ (le_max_left _ _)
      dsimp only [modelTail, s]
      linarith only [Real.rpow_nonneg hx₀.le (-1 / 2)]
    calc
      _ ≤ (1 / 2 : ℝ) * x ^ (-5 / 6 : ℝ) * (-2 * s) :=
        mul_le_mul_of_nonneg_left hsSquare hweight
      _ = -(x ^ (-1 / 3 : ℝ) * s) / Real.sqrt x := by
        rw [Real.sqrt_eq_rpow, ← hratio]
        simp only [div_eq_mul_inv]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right htail hsqrt.le

theorem negativeMass_ge {A B : ℝ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    (3 / 2 : ℝ) * (phase B - phase A) - 15 / 2 ≤ negativeMass A B := by
  have hsub := interval_subset_tailDomain hA hAB
  have hpos (x : ℝ) (hx : x ∈ uIcc A B) : 0 < x :=
    zero_lt_one.trans_le (mem_Ici.mp (hsub hx))
  have hpow : ContinuousOn (fun x : ℝ => x ^ (-5 / 6 : ℝ)) (uIcc A B) :=
    fun x hx => (hasDerivAt_power (hpos x hx) (-5 / 6) (-11 / 6) (by norm_num)).continuousAt.continuousWithinAt
  have hsin : ContinuousOn (fun x => Real.sin (phase x)) (uIcc A B) :=
    fun x hx => (hasDerivAt_phase (hpos x hx)).sin.continuousAt.continuousWithinAt
  have hlower : ContinuousOn lowerDensity (uIcc A B) :=
    (continuousOn_const.mul hpow).mul ((hsin.pow 2).sub hsin)
  have hnegative : ContinuousOn (fun x => max (-integratedTail x) 0 / Real.sqrt x)
      (uIcc A B) :=
    ((continuousOn_integratedTail.mono hsub).neg.sup continuousOn_const).div
      (Real.continuous_sqrt.continuousOn) (fun x hx => (Real.sqrt_pos.2 (hpos x hx)).ne')
  have hcomparison : (∫ x in A..B, lowerDensity x) ≤ negativeMass A B := by
    unfold negativeMass
    apply intervalIntegral.integral_mono_on hAB hlower.intervalIntegrable hnegative.intervalIntegrable
    intro x hx
    exact lowerDensity_le (hA.trans (mem_Icc.mp hx).1)
  have hFTC : (∫ x in A..B, lowerDensity x) = lowerPrimitive B - lowerPrimitive A :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hasDerivAt_lowerPrimitive (hpos x hx)) hlower.intervalIntegrable
  rw [hFTC] at hcomparison
  unfold lowerPrimitive at hcomparison
  linarith only [hcomparison, Real.neg_one_le_sin (2 * phase A), Real.sin_le_one (2 * phase B),
    Real.cos_le_one (phase A), Real.neg_one_le_cos (phase B)]

theorem negativeMass_power_window {b : ℝ} (hb : 1 < b) :
    ∀ᶠ Y : ℝ in atTop, (1 / 2 : ℝ) * Y ^ (b / 6) ≤ negativeMass Y (Y ^ b) := by
  have hsmall : ∀ᶠ Y : ℝ in atTop, Y ^ ((1 - b) / 6) ≤ (1 / 3 : ℝ) :=
    (tendsto_rpow_zero (show (1 - b) / 6 < 0 by linarith)).eventually_le_const (by norm_num)
  have hlarge : ∀ᶠ Y : ℝ in atTop, (15 : ℝ) ≤ Y ^ (b / 6) :=
    (tendsto_rpow_atTop (show 0 < b / 6 by linarith)).eventually_ge_atTop 15
  filter_upwards [eventually_ge_atTop (1 : ℝ), hsmall, hlarge] with Y hY hsmallY hlargeY
  have hY₀ := zero_lt_one.trans_le hY
  have hwindow : Y ≤ Y ^ b := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY hb.le
  have hB : phase (Y ^ b) = Y ^ (b / 6) := by
    unfold phase
    rw [← Real.rpow_mul hY₀.le, show b * (1 / 6 : ℝ) = b / 6 by ring]
  have hA : phase Y = Y ^ ((1 - b) / 6) * Y ^ (b / 6) := by
    unfold phase
    rw [rpow_product hY₀ (show (1 - b) / 6 + b / 6 = 1 / 6 by ring)]
  have hphase : phase Y ≤ (1 / 3 : ℝ) * Y ^ (b / 6) := by
    rw [hA]
    exact mul_le_mul_of_nonneg_right hsmallY (Real.rpow_nonneg hY₀.le _)
  have hmass := negativeMass_ge hY hwindow
  rw [hB] at hmass
  linarith only [hmass, hphase, hlargeY]

/-- The concrete continuum count satisfies both window estimates for its actual tail. -/
theorem continuumCountermodel :
    StrictMonoOn count (Ici 1) ∧
    (∀ x : ℝ, 1 ≤ x → 0 < count x ∧ |count x - x| ≤ (3 / 2 : ℝ) * x ^ (5 / 6 : ℝ)) ∧
    Tendsto (fun x : ℝ => count x / x) atTop (𝓝 1) ∧
    (∀ x : ℝ, 1 ≤ x → IntegrableOn tailKernel (Ioi x) ∧ integratedTail x = modelTail x) ∧
    (∀ A B : ℝ, 1 ≤ A → A ≤ B →
      |signedMass A B + 2 * Real.log (B / A)| ≤ 12 ∧
      (3 / 2 : ℝ) * (B ^ (1 / 6 : ℝ) - A ^ (1 / 6 : ℝ)) - 15 / 2 ≤ negativeMass A B) ∧
    (∀ b : ℝ, 1 < b → ∀ᶠ Y : ℝ in atTop, (1 / 2 : ℝ) * Y ^ (b / 6) ≤
      negativeMass Y (Y ^ b)) :=
  ⟨strictMonoOn_count, fun _ hx => ⟨count_pos hx, count_error hx⟩, count_pnt,
    fun _ hx => ⟨integrableOn_tailKernel hx, integratedTail_eq hx⟩,
    fun _ _ hA hAB => ⟨signedMass_bound hA hAB, negativeMass_ge hA hAB⟩,
    fun _ hb => negativeMass_power_window hb⟩

/-!
## Integer log jumps

The continuum count above uses a real density. To obtain jumps of exactly
`Real.log n`, set `G x = ∫ t in 8..x, countSlope t / Real.log t` for `x ≥ 8`.
The slope bounds and `4/3 < log 8` give `0 ≤ G' ≤ 1`. The selected integers
`n ≥ 9` have floor increment `⌊G n⌋ - ⌊G (n - 1)⌋ = 1`. Their count
`P x = ⌊G ⌊x⌋⌋` differs from `G x` by at most 2.

The discretization proof needs floor telescoping, discrete Abel summation
with `sum_mul_eq_sub_sub_integral_mul`, and continuous integration by parts.
The two identities are
`A₀ x = P x * log x - ∫ t in 8..x, P t / t` and
`count x - count 8 = G x * log x - ∫ t in 8..x, G t / t`.
They give `|A₀ x - count x| ≤ |count 8| + 4 * log x`. The resulting actual
tail error is bounded by `(|count 8| + 4 * (log x + 1)) / x`.
This bound divided by `sqrt x` is integrable on `(8,∞)` by comparison with
`x ^ (-3/2)` and `x ^ (-5/4)`, using `log x ≤ 4 * x ^ (1/4)`. Its integral
bounds the change in both window estimates because `q ↦ max (-q) 0` is 1-Lipschitz.
-/

end DraftOscillatoryCount

#print axioms DraftOscillatoryCount.continuumCountermodel
