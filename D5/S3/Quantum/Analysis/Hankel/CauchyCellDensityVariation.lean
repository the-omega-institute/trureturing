/- GID: D5/S3/Quantum/Analysis/Hankel/CauchyCellDensityVariation
   generality: I
   mirror-B: D5/B/S3/Quantum/Analysis/Hankel/CauchyCellDensityVariation
   mirror-E: none(waiver:analytic-inequality)
   anchors: []
   utility: none
   digest: The logarithmic L¹ modulus of the Cauchy time density. -/

import D5.S3.Quantum.Analysis.Hankel.CauchyCellMass
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

open Filter Function MeasureTheory Real Set
open scoped Topology

namespace D5.S3.Quantum.Analysis.Hankel.CauchyCell

noncomputable section

private theorem expMomentAntiderivative (x : ℝ) :
    HasDerivAt (fun t : ℝ => t * exp (-t)) ((1 - x) * exp (-x)) x := by
  have hexp := (hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  convert (hasDerivAt_id x).mul hexp using 1
  · funext t
    rfl
  · simp only [id_eq, Function.comp_apply]
    ring_nf

/-- The absolute centered first moment of the unit exponential density. -/
private theorem unit_exponential_abs_centered_moment :
    (∫ x in Ioi (0 : ℝ), |x-1| * exp (-x)) = 2 * exp (-1) := by
  let g (x : ℝ) := (1-x) * exp (-x)
  have hglimit : Tendsto (fun x : ℝ => x * exp (-x)) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hmoment : IntegrableOn (fun x : ℝ => x * exp (-x)) (Ioi 0) := by
    simpa only [rpow_one] using
      (integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := 1) (by norm_num) (by norm_num))
  have hg : IntegrableOn g (Ioi 0) := by
    have h := (integrableOn_exp_neg_Ioi 0).sub hmoment
    change IntegrableOn (fun x : ℝ => exp (-x) - x * exp (-x)) (Ioi 0) at h
    simpa only [g, sub_mul, one_mul] using h
  have habs : IntegrableOn (fun x : ℝ => |x-1| * exp (-x)) (Ioi 0) := by
    have heq (x : ℝ) : |x - 1| * exp (-x) = |g x| := by
      change |x - 1| * exp (-x) = |(1 - x) * exp (-x)|
      rw [abs_mul, abs_of_pos (exp_pos _), abs_sub_comm]
    change Integrable (fun x => |x - 1| * exp (-x)) (volume.restrict (Ioi 0))
    simpa only [heq] using hg.abs
  have hleft : (∫ x in (0 : ℝ)..(1 : ℝ), |x-1| * exp (-x)) = exp (-1) := by
    have heq : (∫ x in (0 : ℝ)..(1 : ℝ), |x-1| * exp (-x)) =
        ∫ x in (0 : ℝ)..(1 : ℝ), g x := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      intro x hx
      change |x - 1| * exp (-x) = g x
      rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]
      dsimp [g]
      ring_nf
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => t * exp (-t))
      (fun x _ => expMomentAntiderivative x)]
    · simp
    · exact ((continuous_const.sub continuous_id).mul
        (continuous_exp.comp continuous_neg)).intervalIntegrable _ _
  have hright : (∫ x in Ioi (1 : ℝ), |x-1| * exp (-x)) = exp (-1) := by
    have heq : (∫ x in Ioi (1 : ℝ), |x-1| * exp (-x)) =
        ∫ x in Ioi (1 : ℝ), -g x := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      change |x - 1| * exp (-x) = -g x
      rw [abs_of_nonneg (sub_nonneg.mpr (mem_Ioi.mp hx).le)]
      dsimp [g]
      ring_nf
    rw [heq, integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0)
      (f := fun t : ℝ => -(t * exp (-t)))
      (fun x _ => (expMomentAntiderivative x).neg)
      (hg.neg.mono_set (Ioi_subset_Ioi zero_le_one))]
    · simp
    · simpa using hglimit.neg
  linarith only [intervalIntegral.integral_Ioi_sub_Ioi habs zero_le_one, hleft, hright]


/-- Scale derivative with the seam value inherited from the specified density. -/
private def scaleDerivative (b x : ℝ) : ℝ :=
  if 0 < x then exp (-x / b) * (x / b - 1) / b ^ 2 else 0

private theorem density_hasDerivAt_scale {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasDerivAt (fun c => density c x) (scaleDerivative b x) b := by
  by_cases hx : 0 < x
  · simp only [density, scaleDerivative, ite_eq_left hx]
    have hq := (hasDerivAt_const b (-x)).div (hasDerivAt_id b) hb.ne'
    have he := (hasDerivAt_exp (-x / b)).comp b hq
    have hd := he.div (hasDerivAt_id b) hb.ne'
    convert hd using 1
    · funext c
      rfl
    · simp only [id_eq, Function.comp_apply]
      field_simp [hb.ne']
      ring_nf
  · simp only [density, scaleDerivative, ite_eq_right hx]
    exact hasDerivAt_const b 0

private theorem density_scaleDerivative_L1 {b : ℝ} (hb : 0 < b) :
    (∫ x : ℝ, |scaleDerivative b x|) = 2 * exp (-1) / b := by
  let m (t : ℝ) : ℝ := |t - 1| * exp (-t)
  have hsupport (x : ℝ) (hx : x ∉ Ioi (0 : ℝ)) : |scaleDerivative b x| = 0 := by
    have hn : ¬ 0 < x := hx
    simp [scaleDerivative, hn]
  have hpoint (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      |scaleDerivative b x| = (b ^ 2)⁻¹ * m (x * b⁻¹) := by
    rw [scaleDerivative, ite_eq_left (mem_Ioi.mp hx), abs_div, abs_mul,
      abs_of_pos (exp_pos _), abs_of_nonneg (sq_nonneg b)]
    dsimp [m]
    rw [← div_eq_mul_inv]
    ring_nf
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupport,
    setIntegral_congr_fun measurableSet_Ioi hpoint, integral_const_mul,
    integral_comp_mul_right_Ioi m 0 (inv_pos.mpr hb), zero_mul, smul_eq_mul, inv_inv]
  change (b ^ 2)⁻¹ * (b * (∫ x in Ioi (0 : ℝ), |x-1| * exp (-x))) = _
  rw [unit_exponential_abs_centered_moment]
  field_simp [hb.ne']


private theorem scaleDerivative_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (scaleDerivative b) := by
  let m (t : ℝ) := (t - 1) * exp (-t)
  have hmoment : IntegrableOn (fun t : ℝ => t * exp (-t)) (Ioi 0) := by
    simpa only [rpow_one] using
      (integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := 1) (by norm_num) (by norm_num))
  have hm : IntegrableOn m (Ioi 0) := by
    have h := hmoment.sub (integrableOn_exp_neg_Ioi 0)
    change IntegrableOn (fun t : ℝ => t * exp (-t) - exp (-t)) (Ioi 0) at h
    simpa only [m, sub_mul, one_mul] using h
  have scaled : IntegrableOn (fun x : ℝ => m (x * b⁻¹)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_right_iff m 0 (inv_pos.mpr hb)).2 (by simpa using hm)
  have h : Integrable (Set.indicator (Ioi 0) (fun x => m (x * b⁻¹) / b ^ 2)) :=
    (integrable_indicator_iff measurableSet_Ioi).2 (scaled.div_const _)
  convert h using 1
  funext x
  by_cases hx : 0 < x
  · rw [scaleDerivative, ite_eq_left hx, indicator_of_mem (mem_Ioi.mpr hx)]
    simp only [m, ← div_eq_mul_inv, neg_div, mul_comm]
  · rw [scaleDerivative, ite_eq_right hx, indicator_of_notMem (fun hz => hx (mem_Ioi.mp hz))]

private theorem scaleDerivative_measurable : Measurable (uncurry scaleDerivative) := by
  have hfst : Measurable (Prod.fst : ℝ × ℝ → ℝ) := measurable_fst
  have hsnd : Measurable (Prod.snd : ℝ × ℝ → ℝ) := measurable_snd
  have hcondition : MeasurableSet {p : ℝ × ℝ | 0 < p.2} :=
    measurableSet_lt measurable_const hsnd
  apply Measurable.ite hcondition
  · fun_prop
  · exact measurable_const

/-- The L¹ distance of the two positive-scale exponential densities has a logarithmic bound. -/
theorem density_L1_scale_bound {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x : ℝ, |density b x - density a x|) ≤ 2 * exp (-1) * log (b / a) := by
  let f (t x : ℝ) := |scaleDerivative t x|
  have hcont : ContinuousOn (fun t : ℝ => 2 * exp (-1) / t) (Icc a b) := by
    apply continuousOn_const.div continuousOn_id
    intro t ht
    exact (ha.trans_le ht.1).ne'
  have hf : Integrable (uncurry f) ((volume.restrict (Ioc a b)).prod volume) := by
    have hmeas : Measurable (uncurry f) := by
      change Measurable (fun p : ℝ × ℝ => |scaleDerivative p.1 p.2|)
      simpa only [Real.norm_eq_abs, uncurry] using scaleDerivative_measurable.norm
    refine (integrable_prod_iff hmeas.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · rw [ae_restrict_iff' measurableSet_Ioc]
      exact ae_of_all _ fun t ht => (scaleDerivative_integrable (ha.trans ht.1)).abs
    · have hi : IntegrableOn (fun t : ℝ => 2 * exp (-1) / t) (Ioc a b) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
          ((uIcc_of_le hab).symm ▸ hcont).intervalIntegrable
      refine hi.congr (Filter.EventuallyEq.symm ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      change (∫ y : ℝ, ‖f t y‖) = _
      simp only [f, Real.norm_eq_abs, abs_abs, density_scaleDerivative_L1 (ha.trans ht.1)]
  have point (x : ℝ) : |density b x - density a x| ≤ ∫ t in Ioc a b, f t x := by
    have hc : ContinuousOn (fun t => scaleDerivative t x) (Icc a b) := by
      by_cases hx : 0 < x
      · simp only [scaleDerivative, ite_eq_left hx]
        have hn (t : ℝ) (ht : t ∈ Icc a b) : t ≠ 0 := (ha.trans_le ht.1).ne'
        have hExp : ContinuousOn (fun t : ℝ => exp (-x / t)) (Icc a b) :=
          continuous_exp.comp_continuousOn (continuousOn_const.div continuousOn_id hn)
        have hRatio : ContinuousOn (fun t : ℝ => x / t - 1) (Icc a b) :=
          (continuousOn_const.div continuousOn_id hn).sub continuousOn_const
        exact (hExp.mul hRatio).div (continuous_id.pow 2).continuousOn
          (fun t ht => pow_ne_zero _ (hn t ht))
      · simp only [scaleDerivative, ite_eq_right hx, continuousOn_const]
    have hi : IntervalIntegrable (fun t => scaleDerivative t x) volume a b :=
      ((uIcc_of_le hab).symm ▸ hc).intervalIntegrable
    have heq : (∫ t in a..b, scaleDerivative t x) = density b x - density a x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => density_hasDerivAt_scale (ha.trans_le ((uIcc_of_le hab) ▸ ht).1) x) hi
    rw [← heq, ← intervalIntegral.integral_of_le hab]
    exact intervalIntegral.abs_integral_le_integral_abs hab
  calc
    _ ≤ ∫ x : ℝ, ∫ t in Ioc a b, f t x := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hf.integral_prod_right
      exact ae_of_all _ point
    _ = ∫ t in Ioc a b, ∫ x : ℝ, f t x := (integral_integral_swap hf).symm
    _ = ∫ t in Ioc a b, 2 * exp (-1) / t := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      exact density_scaleDerivative_L1 (ha.trans ht.1)
    _ = _ := by
      rw [← intervalIntegral.integral_of_le hab]
      simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul]
      rw [integral_inv]
      · rfl
      · rw [uIcc_of_le hab]
        exact fun hz => ha.not_ge hz.1


end
end D5.S3.Quantum.Analysis.Hankel.CauchyCell
