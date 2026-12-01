/- GID: D5/S3/Analytic/ShiftedXiPoisson/SingleZeroDeficit
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/SingleZeroDeficit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.SpecialFunctions.ImproperIntegrals]
   utility: none
   digest: Uniform localization of the deficit from one zero with its multiplicity. -/

import D5.S3.Analytic.OriginalHalfBinomialIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic

/-! Localization of a single zero's Poisson deficit. -/

set_option autoImplicit false

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.SingleZeroDeficit

open MeasureTheory Set Filter
open ProbabilityTheory
open D5.S3.Analytic.OriginalHalfBinomialIntegral
open scoped NNReal Topology

/-- The loss in one shifted factor at normalized distance `u`. -/
def deficit (m : ℕ) (r u : ℝ) : ℝ := 1 - (1 - r / (1 + u ^ 2)) ^ m

private theorem deficit_bounds (m : ℕ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    0 ≤ deficit m r u ∧ deficit m r u ≤ (m : ℝ) * (1 + u ^ 2)⁻¹ := by
  have hu : 0 < (1 + u ^ 2) := by positivity
  have h₀ : 0 ≤ r / (1 + u ^ 2) := div_nonneg hr.1 hu.le
  have h₁ : r / (1 + u ^ 2) ≤ 1 := (div_le_one hu).2 (by linarith [hr.2, sq_nonneg u])
  have hBernoulli := one_add_mul_sub_le_pow (a := 1 - r / (1 + u ^ 2))
    (by linarith : -1 ≤ 1 - r / (1 + u ^ 2)) m
  constructor
  · exact sub_nonneg.mpr (pow_le_one₀ (by linarith : 0 ≤ 1 - r / (1 + u ^ 2))
      (by linarith : 1 - r / (1 + u ^ 2) ≤ 1))
  · unfold deficit
    calc
      1 - (1 - r / (1 + u ^ 2)) ^ m ≤ (m : ℝ) * (r / (1 + u ^ 2)) := by
        linarith only [hBernoulli]
      _ ≤ (m : ℝ) * (1 + u ^ 2)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
        simpa only [one_div] using div_le_div_of_nonneg_right hr.2 hu.le

private theorem continuous_deficit (m : ℕ) (r : ℝ) : Continuous (deficit m r) := by
  unfold deficit
  exact continuous_const.sub ((continuous_const.sub
    (continuous_const.div (continuous_const.add (continuous_id.pow 2))
      (fun u => (by positivity : 0 < (1 : ℝ) + u ^ 2).ne'))).pow m)

private theorem integrable_deficit (m : ℕ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    Integrable (deficit m r) :=
  (integrable_inv_one_add_sq.const_mul (m : ℝ)).mono'
    (continuous_deficit m r).aestronglyMeasurable
    (Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (deficit_bounds m hr u).1]
      exact (deficit_bounds m hr u).2)

private theorem weighted_deficit_error (m : ℕ) (φ : ℝ → ℝ) (hφ : Continuous φ)
    {C : ℝ} (hb : ∀ t, ‖φ t‖ ≤ C) (γ h : ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ‖(∫ u : ℝ, deficit m r u * φ (γ + h * u)) - φ γ * ∫ u : ℝ, deficit m r u‖ ≤
      ∫ u : ℝ, ((m : ℝ) * (1 + u ^ 2)⁻¹) * ‖φ (γ + h * u) - φ γ‖ := by
  have hweight : Continuous (fun u : ℝ => φ (γ + h * u)) :=
    hφ.comp (continuous_const.add (continuous_const.mul continuous_id))
  have herr_cont : Continuous (fun u : ℝ => ‖φ (γ + h * u) - φ γ‖) :=
    (hweight.sub continuous_const).norm
  have herr_bound (u : ℝ) : ‖φ (γ + h * u) - φ γ‖ ≤ C + C :=
    (norm_sub_le _ _).trans (add_le_add (hb _) (hb _))
  have hm := integrable_deficit m hr
  have hweighted : Integrable (fun u : ℝ => deficit m r u * φ (γ + h * u)) :=
    hm.mul_bdd hweight.aestronglyMeasurable (Eventually.of_forall fun u => hb _)
  have hconstant := hm.mul_const (φ γ)
  have hmajor : Integrable
      (fun u : ℝ => ((m : ℝ) * (1 + u ^ 2)⁻¹) * ‖φ (γ + h * u) - φ γ‖) :=
    (integrable_inv_one_add_sq.const_mul (m : ℝ)).mul_bdd herr_cont.aestronglyMeasurable
      (Eventually.of_forall fun u => by simpa using herr_bound u)
  have hdiff : ∫ u : ℝ, deficit m r u * (φ (γ + h * u) - φ γ) =
      (∫ u : ℝ, deficit m r u * φ (γ + h * u)) - φ γ * ∫ u : ℝ, deficit m r u := by
    simp_rw [mul_sub]
    rw [integral_sub hweighted hconstant, integral_mul_const, mul_comm (φ γ)]
  rw [← hdiff]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae ?_ hmajor (Eventually.of_forall fun u => ?_))
  · simpa only [Pi.sub_apply, mul_sub] using (hweighted.sub hconstant).norm
  · dsimp only
    rw [norm_mul, Real.norm_of_nonneg (deficit_bounds m hr u).1]
    exact mul_le_mul_of_nonneg_right (deficit_bounds m hr u).2 (norm_nonneg _)

private theorem weighted_deficit_majorant_tendsto_zero (m : ℕ) (φ : ℝ → ℝ)
    (hφ : Continuous φ) {C : ℝ} (hb : ∀ t, ‖φ t‖ ≤ C) (γ : ℝ) :
    Tendsto (fun h : ℝ => ∫ u : ℝ,
      ((m : ℝ) * (1 + u ^ 2)⁻¹) * ‖φ (γ + h * u) - φ γ‖) (𝓝 0) (𝓝 0) := by
  have h₀ (u : ℝ) : 0 ≤ (m : ℝ) * (1 + u ^ 2)⁻¹ := by positivity
  have hm : Continuous (fun u : ℝ => (m : ℝ) * (1 + u ^ 2)⁻¹) :=
    continuous_const.mul ((continuous_const.add (continuous_id.pow 2)).inv₀
      fun u => (by positivity : 0 < (1 : ℝ) + u ^ 2).ne')
  have hconv := tendsto_integral_filter_of_dominated_convergence
    (l := 𝓝 (0 : ℝ)) (μ := volume)
    (F := fun h u : ℝ => ((m : ℝ) * (1 + u ^ 2)⁻¹) * ‖φ (γ + h * u) - φ γ‖)
    (f := fun _ : ℝ => (0 : ℝ))
    (fun u => ((m : ℝ) * (1 + u ^ 2)⁻¹) * (C + C))
    (Eventually.of_forall fun h => (hm.mul ((hφ.comp
      (continuous_const.add (continuous_const.mul continuous_id))).sub
        continuous_const).norm).aestronglyMeasurable)
    (Eventually.of_forall fun h => Eventually.of_forall fun u => by
      rw [norm_mul, Real.norm_of_nonneg (h₀ u), norm_norm]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (hb _) (hb _))) (h₀ u))
    ((integrable_inv_one_add_sq.const_mul (m : ℝ)).mul_const (C + C))
    (Eventually.of_forall fun u => by
      have hc : Continuous (fun h : ℝ =>
          ((m : ℝ) * (1 + u ^ 2)⁻¹) * ‖φ (γ + h * u) - φ γ‖) :=
        continuous_const.mul ((hφ.comp
          (continuous_const.add (continuous_id.mul continuous_const))).sub
            continuous_const).norm
      have ht := hc.continuousAt (x := (0 : ℝ)).tendsto
      simpa only [zero_mul, add_zero, sub_self, norm_zero, mul_zero] using ht)
  simpa only [integral_zero] using hconv

/-- The rescaled deficit converges uniformly in depth against a bounded continuous weight. -/
private theorem uniform_weighted_deficit (m : ℕ) (φ : ℝ → ℝ) (hφ : Continuous φ)
    {C : ℝ} (hb : ∀ t, ‖φ t‖ ≤ C) (γ : ℝ) :
    TendstoUniformlyOn
      (fun h r : ℝ => ∫ u : ℝ, deficit m r u * φ (γ + h * u))
      (fun r : ℝ => φ γ * ∫ u : ℝ, deficit m r u)
      (𝓝 0) (Icc (0 : ℝ) 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(weighted_deficit_majorant_tendsto_zero m φ hφ hb γ).eventually_lt_const hε]
    with h hsmall
  intro r hr
  rw [dist_comm, dist_eq_norm]
  exact (weighted_deficit_error m φ hφ hb γ h hr).trans_lt hsmall

private theorem scaled_weighted_integral (m : ℕ) (φ : ℝ → ℝ) (γ : ℝ)
    {h : ℝ} (hh : 0 < h) (r : ℝ) :
    (∫ u : ℝ, deficit m r u * φ (γ + h * u)) =
      h⁻¹ * ∫ t : ℝ, deficit m r ((t - γ) / h) * φ t := by
  let f : ℝ → ℝ := fun t => deficit m r ((t - γ) / h) * φ t
  have hscale := Measure.integral_comp_mul_left (fun v : ℝ => f (γ + v)) h
  rw [abs_of_pos (inv_pos.mpr hh), smul_eq_mul, integral_add_left_eq_self] at hscale
  convert hscale using 1
  congr 1
  ext u
  have harg : (γ + h * u - γ) / h = u := by
    field_simp
    ring
  simp only [f, harg]

/-- At a fixed Poisson width and ordinate, rescaled single-zero deficits localize uniformly
in the depth in `[0,1]`. -/
theorem poisson_deficit_localization (a : ℝ≥0) (ha : 0 < a) (γ : ℝ) (m : ℕ) :
    (∀ r ∈ Icc (0 : ℝ) 1, Integrable (deficit m r) ∧
      ∀ h : ℝ, 0 < h → Integrable
        (fun t : ℝ => deficit m r ((t - γ) / h) * cauchyPDFReal 0 a t)) ∧
    TendstoUniformlyOn
      (fun h r : ℝ => h⁻¹ *
        ∫ t : ℝ, deficit m r ((t - γ) / h) * cauchyPDFReal 0 a t)
      (fun r : ℝ => cauchyPDFReal 0 a γ * ∫ u : ℝ, deficit m r u)
      (𝓝[>] (0 : ℝ)) (Icc (0 : ℝ) 1) := by
  have ha' : 0 < (a : ℝ) := ha
  have hφ : Continuous (cauchyPDFReal 0 a) := by
    change Continuous (fun t : ℝ => cauchyPDFReal 0 a t)
    simp only [cauchyPDFReal_def, sub_zero]
    exact continuous_const.mul ((continuous_id.pow 2 |>.add continuous_const).inv₀
      fun t => (by positivity : 0 < t ^ 2 + (a : ℝ) ^ 2).ne')
  have hb (t : ℝ) : ‖cauchyPDFReal 0 a t‖ ≤ Real.pi⁻¹ * (a : ℝ)⁻¹ := by
    rw [Real.norm_of_nonneg (le_of_lt (cauchyPDF_pos 0 ha.ne' t)),
      cauchyPDFReal_def', NNReal.coe_inv]
    refine mul_le_of_le_one_right (by positivity : 0 ≤ Real.pi⁻¹ * (a : ℝ)⁻¹) ?_
    exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg ((t - 0) / (a : ℝ))])
  constructor
  · intro r hr
    refine ⟨integrable_deficit m hr, fun h hh => ?_⟩
    apply ((integrable_deficit m hr).comp_mul_left' (R := h⁻¹)
      (inv_ne_zero hh.ne')).comp_add_right (-γ) |>.mul_bdd hφ.aestronglyMeasurable
        (Eventually.of_forall hb) |>.congr
    exact Eventually.of_forall fun t => by simp [div_eq_inv_mul, sub_eq_add_neg]
  · have hlocal := uniform_weighted_deficit m (cauchyPDFReal 0 a) hφ hb γ
    have ht := tendstoUniformlyOn_iff_tendstoUniformlyOnFilter.mpr
      ((tendstoUniformlyOn_iff_tendstoUniformlyOnFilter.mp hlocal).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    refine ht.congr ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with h hh
    intro r _
    exact scaled_weighted_integral m (cauchyPDFReal 0 a) γ hh r

private theorem sum_central_moments (m : ℕ) : (∑ j ∈ Finset.range m, b j) = 2 * m * b m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, b_succ]
      push_cast
      have hn : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
      field_simp

private theorem symmetric_sine_moment (j : ℕ) :
    (∫ θ : ℝ in -(Real.pi / 2)..Real.pi / 2, Real.sin θ ^ (2 * j)) = Real.pi * b j := by
  have hc : Continuous (fun θ : ℝ => Real.sin θ ^ (2 * j)) :=
    Real.continuous_sin.pow (2 * j)
  have hs := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-(Real.pi / 2)) 0)
    (hc.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
  have hn : (∫ θ : ℝ in -(Real.pi / 2)..0, Real.sin θ ^ (2 * j)) =
      ∫ θ : ℝ in 0..Real.pi / 2, Real.sin θ ^ (2 * j) := by
    simpa only [Real.sin_neg, pow_mul, neg_sq, neg_neg, neg_zero] using
      (intervalIntegral.integral_comp_neg (fun θ : ℝ => Real.sin θ ^ (2 * j))
        (a := -(Real.pi / 2)) (b := 0))
  rw [← hs, hn, sine_moment]
  ring

private theorem tangent_deficit (m : ℕ) {θ : ℝ}
    (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (1 / Real.cos θ ^ 2) * deficit m 1 (Real.tan θ) =
      ∑ j ∈ Finset.range m, Real.sin θ ^ (2 * j) := by
  have hc := (Real.cos_pos_of_mem_Ioo hθ).ne'
  have hu : (1 : ℝ) + Real.tan θ ^ 2 ≠ 0 := (by positivity :
    0 < 1 + Real.tan θ ^ 2).ne'
  have hbase : 1 - 1 / (1 + Real.tan θ ^ 2) = Real.sin θ ^ 2 := by
    rw [← Real.tan_sq_div_one_add_tan_sq hc]
    field_simp
    ring
  have hcos : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by
    linarith only [Real.sin_sq_add_cos_sq θ]
  have hgeom : 1 - (Real.sin θ ^ 2) ^ m =
      (∑ j ∈ Finset.range m, Real.sin θ ^ (2 * j)) * Real.cos θ ^ 2 := by
    rw [← hcos]
    simpa only [pow_mul] using (geom_sum_mul_neg (Real.sin θ ^ 2) m).symm
  rw [deficit, hbase, hgeom]
  field_simp

/-- The full-depth loss from a multiplicity-`m` zero has an exact central-binomial mass. -/
theorem endpoint_deficit_mass (m : ℕ) :
    (∫ u : ℝ, deficit m 1 u) = 2 * Real.pi * m * b m := by
  have ht := integral_image_eq_integral_abs_deriv_smul
    (measurableSet_Ioo (a := -(Real.pi / 2)) (b := Real.pi / 2))
    (fun θ hθ => (Real.hasDerivAt_tan_of_mem_Ioo hθ).hasDerivWithinAt)
    Real.strictMonoOn_tan.injOn (deficit m 1)
  rw [Real.image_tan_Ioo, setIntegral_univ] at ht
  rw [ht]
  calc
    _ = ∫ θ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
        ∑ j ∈ Finset.range m, Real.sin θ ^ (2 * j) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro θ hθ
      dsimp only
      rw [smul_eq_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / Real.cos θ ^ 2)]
      exact tangent_deficit m hθ
    _ = ∑ j ∈ Finset.range m,
        ∫ θ : ℝ in -(Real.pi / 2)..Real.pi / 2, Real.sin θ ^ (2 * j) := by
      simp only [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] :
        -(Real.pi / 2) ≤ Real.pi / 2), ← restrict_Ioo_eq_restrict_Ioc]
      apply integral_finsetSum
      intro j hj
      rw [restrict_Ioo_eq_restrict_Ioc]
      exact ((Real.continuous_sin.pow (2 * j)).intervalIntegrable _ _).1
    _ = _ := by
      simp only [symmetric_sine_moment, ← Finset.mul_sum, sum_central_moments]
      ring

end D5.S3.Analytic.ShiftedXiPoisson.SingleZeroDeficit
