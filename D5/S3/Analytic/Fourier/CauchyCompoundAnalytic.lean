/- GID: D5/S3/Analytic/Fourier/CauchyCompoundAnalytic
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCompoundAnalytic
   mirror-E: none(waiver:symbolic-proof-no-numeric-artifact)
   anchors: []
   utility: none
   digest: Real analyticity of the continued Cauchy determinant and its logarithm. -/

import D5.S3.Analytic.Fourier.CauchyCompoundMoment
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Parameter analyticity of the continued Cauchy compound -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.Fourier.CauchyCompoundAnalytic

open MeasureTheory Set Filter
open CauchyCompoundMoment
open D5.S3.Arith.Lattices.HilbertSmith.CauchyDeterminant
open scoped BigOperators Topology

noncomputable section

private theorem integrableOn_shifted_inv_pow {δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    (hn : 1 < n) : IntegrableOn (fun w : ℝ => (w + δ)⁻¹ ^ n) (Ioi 0) := by
  have hp : -(n : ℝ) < -1 := by exact_mod_cast (show -(n : ℤ) < -1 by omega)
  have h := integrableOn_Ioi_rpow_of_lt hp hδ
  have hshift := ((measurePreserving_add_right (volume : Measure ℝ) δ).integrableOn_comp_preimage
    (MeasurableEquiv.addRight δ).measurableEmbedding).mpr h
  have hpre : (fun w : ℝ => w + δ) ⁻¹' Ioi δ = Ioi 0 := by
    ext w
    simp
  simpa only [hpre, Function.comp_def, Real.rpow_neg_natCast, zpow_neg, zpow_natCast,
    inv_pow] using hshift

private theorem continuedCauchy_analyticAt {N u x b : ℝ} (hu : 0 < N - b + u)
    (hx : 0 < N + b + x) : AnalyticAt ℝ (fun t => continuedCauchy N t u x) b := by
  let δ := min (N - b + u) (N + b + x) / 2
  have hδ : 0 < δ := half_pos (lt_min hu hx)
  have hleft : 2 * δ ≤ N - b + u := by
    dsimp [δ]
    linarith [min_le_left (N - b + u) (N + b + x)]
  have hright : 2 * δ ≤ N + b + x := by
    dsimp [δ]
    linarith [min_le_right (N - b + u) (N + b + x)]
  let s : Set ℂ := Metric.ball (b : ℂ) δ
  let left (z : ℂ) (w : ℝ) := (↑(w + N + u) : ℂ) - z
  let right (z : ℂ) (w : ℝ) := (↑(w + N + x) : ℂ) + z
  let f (z : ℂ) (w : ℝ) := (left z w)⁻¹ * (right z w)⁻¹
  let f' (z : ℂ) (w : ℝ) :=
    (left z w)⁻¹ ^ 2 * (right z w)⁻¹ - (left z w)⁻¹ * (right z w)⁻¹ ^ 2
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have hb : (b : ℂ) ∈ s := Metric.mem_ball_self hδ
  have hnorm (z : ℂ) (hz : z ∈ s) (w : ℝ) :
      w + δ ≤ ‖left z w‖ ∧ w + δ ≤ ‖right z w‖ := by
    have hz' : ‖z - (b : ℂ)‖ < δ := by
      simpa only [dist_eq_norm] using Metric.mem_ball.mp hz
    have hre : |z.re - b| < δ := by
      simpa only [Complex.sub_re, Complex.ofReal_re] using
        (Complex.abs_re_le_norm (z - (b : ℂ))).trans_lt hz'
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hre
    constructor
    · apply le_trans _ (Complex.re_le_norm _)
      change w + δ ≤ w + N + u - z.re
      linarith
    · apply le_trans _ (Complex.re_le_norm _)
      change w + δ ≤ w + N + x + z.re
      linarith
  have hrecip (z : ℂ) (hz : z ∈ s) (w : ℝ) (hw : 0 < w) :
      ‖(left z w)⁻¹‖ ≤ (w + δ)⁻¹ ∧ ‖(right z w)⁻¹‖ ≤ (w + δ)⁻¹ := by
    obtain ⟨hl, hr⟩ := hnorm z hz w
    simp only [norm_inv]
    exact ⟨inv_anti₀ (add_pos hw hδ) hl, inv_anti₀ (add_pos hw hδ) hr⟩
  have hmeas (z : ℂ) : AEStronglyMeasurable (f z) μ := by
    dsimp [f, left, right]
    fun_prop
  have hmeas' (z : ℂ) : AEStronglyMeasurable (f' z) μ := by
    dsimp [f', left, right]
    fun_prop
  have hwp : ∀ᵐ w : ℝ ∂μ, 0 < w := ae_restrict_mem measurableSet_Ioi
  have hint (z : ℂ) (hz : z ∈ s) : Integrable (f z) μ := by
    apply (integrableOn_shifted_inv_pow hδ (n := 2) (by decide)).mono' (hmeas z)
    filter_upwards [hwp] with w hw
    obtain ⟨hl, hr⟩ := hrecip z hz w hw
    rw [show ‖f z w‖ = ‖(left z w)⁻¹‖ * ‖(right z w)⁻¹‖ from norm_mul _ _, pow_two]
    exact mul_le_mul hl hr (norm_nonneg _) (inv_nonneg.mpr (add_pos hw hδ).le)
  have hbound : ∀ᵐ w ∂μ, ∀ z ∈ s, ‖f' z w‖ ≤ 2 * (w + δ)⁻¹ ^ 3 := by
    filter_upwards [hwp] with w hw z hz
    obtain ⟨hl, hr⟩ := hrecip z hz w hw
    let r := (w + δ)⁻¹
    have hr0 : 0 ≤ r := inv_nonneg.mpr (add_pos hw hδ).le
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, norm_pow]
    calc
      _ ≤ r ^ 2 * r + r * r ^ 2 :=
        add_le_add
          (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hl _) hr (norm_nonneg _) (sq_nonneg _))
          (mul_le_mul hl (pow_le_pow_left₀ (norm_nonneg _) hr _) (sq_nonneg _) hr0)
      _ = _ := by change r ^ 2 * r + r * r ^ 2 = 2 * r ^ 3; ring
  have hderiv : ∀ᵐ w ∂μ, ∀ z ∈ s, HasDerivAt (fun t => f t w) (f' z w) z := by
    filter_upwards [hwp] with w hw z hz
    obtain ⟨hl, hr⟩ := hnorm z hz w
    have hl' : left z w ≠ 0 := norm_pos_iff.mp ((add_pos hw hδ).trans_le hl)
    have hr' : right z w ≠ 0 := norm_pos_iff.mp ((add_pos hw hδ).trans_le hr)
    have dl : HasDerivAt (fun t => left t w) (-1) z := by
      simpa only [left] using (hasDerivAt_id' z).const_sub (↑(w + N + u) : ℂ)
    have dr : HasDerivAt (fun t => right t w) 1 z := by
      simpa only [right] using (hasDerivAt_id' z).const_add (↑(w + N + x) : ℂ)
    convert (dl.inv hl').mul (dr.inv hr') using 1
    simp only [f', Pi.inv_apply, neg_neg, one_div, ← inv_pow, neg_div, mul_neg,
      sub_eq_add_neg]
  have holomorphic : DifferentiableOn ℂ (fun z => ∫ w, f z w ∂μ) s := by
    intro z hz
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.isOpen_ball.mem_nhds hz) (Eventually.of_forall hmeas) (hint z hz)
      (hmeas' z) hbound ((integrableOn_shifted_inv_pow hδ (n := 3) (by decide)).const_mul 2)
      hderiv
    exact hd.2.differentiableAt.differentiableWithinAt
  have analytic := holomorphic.analyticAt (Metric.ball_mem_nhds (b : ℂ) hδ)
  have hrestrict := analytic.re_ofReal
  have heq (t : ℝ) : (∫ w, f (t : ℂ) w ∂μ).re = continuedCauchy N t u x := by
    have hcast (w : ℝ) : f (t : ℂ) w =
        (( ((w + (N - t + u)) * (w + (N + t + x)))⁻¹ : ℝ) : ℂ) := by
      push_cast
      have hl : left (t : ℂ) w = ↑w + (↑N - ↑t + ↑u) := by
        simp only [left, Complex.ofReal_add]
        ring
      have hr : right (t : ℂ) w = ↑w + (↑N + ↑t + ↑x) := by
        simp only [right, Complex.ofReal_add]
        ring
      dsimp only [f]
      rw [hl, hr, mul_inv]
    simp only [hcast, integral_complex_ofReal, Complex.ofReal_re, continuedCauchy, μ]
  simpa only [heq] using hrestrict

variable {k : ℕ} {N m b : ℝ} {U X : Fin k → ℝ}

/-- For fixed admissible outer tuples, the actual determinant is real analytic
in a neighborhood of each parameter in the closed signed interval. -/
theorem continuedCauchyCompound_analyticAt (hb : b ∈ Icc (-N) N)
    (hU : U ∈ orderedChamber m) (hX : X ∈ orderedChamber m) :
    AnalyticAt ℝ (fun t => continuedCauchyCompound N t U X) b := by
  classical
  simp only [continuedCauchyCompound, Matrix.det_apply', Matrix.of_apply]
  refine Finset.analyticAt_fun_sum _ fun σ _ => ?_
  refine analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => ?_)
  exact continuedCauchy_analyticAt (by linarith [hb.2, (hU.2 (σ i)).1])
    (by linarith [hb.1, (hX.2 i).1])

/-- For fixed admissible outer tuples in positive dimension, the logarithm of
the actual determinant is real analytic at every parameter in the closed
signed interval, including in open neighborhoods of both endpoints. -/
theorem continuedCauchyCompound_log_analyticAt (hk : 0 < k) (hN : 0 < N) (hm : 0 < m)
    (hb : b ∈ Icc (-N) N) (hU : U ∈ orderedChamber m) (hX : X ∈ orderedChamber m) :
    AnalyticAt ℝ (fun t => Real.log (continuedCauchyCompound N t U X)) b := by
  apply (continuedCauchyCompound_analyticAt hb hU hX).log
  obtain ⟨heq, hpos⟩ := continuedCauchyCompound_eq_compact hk N m b hN hm hb U X hU hX
  rw [heq]
  exact mul_pos (mul_pos (mul_pos (pow_pos (inv_pos.mpr (add_pos hN hm)) _)
    (differences_pos hU.1)) (differences_pos hX.1)) hpos

end

end D5.S3.Analytic.Fourier.CauchyCompoundAnalytic
