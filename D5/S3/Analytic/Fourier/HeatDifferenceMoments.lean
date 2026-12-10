/- GID: D5/S3/Analytic/Fourier/HeatDifferenceMoments
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/HeatDifferenceMoments
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A lower bound for the sum of two heat-difference moments under strong L² convergence. -/

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Heat differences and limiting weighted energy -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace D5.S3.Analytic.Fourier.HeatDifferenceMoments

noncomputable section

/-- The nonnegative heat-difference quotient for a nonnegative weight. -/
def heatWeight (γ : ℝ) (a : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 - Real.exp (-γ * (a : ℝ))) / γ)

/-- The integral of a weight against the squared norm of an L² profile. -/
def weightedMoment (μ : Measure ℝ) (w : ℝ → ℝ≥0∞) (f : Lp ℂ 2 μ) : ℝ≥0∞ :=
  ∫⁻ x, w x * ‖f x‖ₑ ^ 2 ∂μ

private theorem heatWeight_tendsto (a : ℝ≥0) :
    Tendsto (fun γ : ℝ => heatWeight γ a) (𝓝[>] 0) (𝓝 (a : ℝ≥0∞)) := by
  have hlinear : HasDerivAt (fun γ : ℝ => -γ * (a : ℝ)) (-(a : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.mul_const (a : ℝ))
  have hdiff :
      HasDerivAt (fun γ : ℝ => 1 - Real.exp (-γ * (a : ℝ))) (a : ℝ) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hlinear.exp
  have hquot :
      Tendsto (fun γ : ℝ => (1 - Real.exp (-γ * (a : ℝ))) / γ) (𝓝[>] 0) (𝓝 (a : ℝ)) := by
    simpa [div_eq_inv_mul] using hdiff.tendsto_slope_zero_right
  rw [← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.continuous_ofReal.continuousAt (x := (a : ℝ))).tendsto.comp hquot

/-- The sum of the limiting weighted moments is bounded by the lower limit of
the sums of the heat-difference moments. -/
theorem weightedMoment_add_le_liminf
    (μ : Measure ℝ) (a b : ℝ → ℝ≥0) (ha : AEMeasurable a μ) (hb : AEMeasurable b μ)
    (f g : Lp ℂ 2 μ) (gs : ℕ → Lp ℂ 2 μ) (hg : Tendsto gs atTop (𝓝 g))
    (γ : ℕ → ℝ) (hγpos : ∀ n, 0 < γ n) (hγ : Tendsto γ atTop (𝓝 0)) :
    weightedMoment μ (fun x => (a x : ℝ≥0∞)) f +
        weightedMoment μ (fun x => (b x : ℝ≥0∞)) g ≤
      liminf (fun n => weightedMoment μ (fun x => heatWeight (γ n) (a x)) f +
        weightedMoment μ (fun x => heatWeight (γ n) (b x)) (gs n)) atTop := by
  let E (n : ℕ) := weightedMoment μ (fun x => heatWeight (γ n) (a x)) f +
    weightedMoment μ (fun x => heatWeight (γ n) (b x)) (gs n)
  change _ ≤ liminf E atTop
  obtain ⟨ns, hE, hns⟩ := exists_seq_tendsto_liminf (f := atTop) (u := E)
  obtain ⟨ks, hks, hpoint⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hg.comp hns)).exists_seq_tendsto_ae
  let idx (n : ℕ) := ns (ks n)
  have hidx : Tendsto idx atTop atTop := hns.comp hks.tendsto_atTop
  have hγright : Tendsto γ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hγ, Eventually.of_forall hγpos⟩
  let A (n : ℕ) (x : ℝ) := heatWeight (γ (idx n)) (a x) * ‖f x‖ₑ ^ 2
  let C (n : ℕ) (x : ℝ) := heatWeight (γ (idx n)) (b x) * ‖gs (idx n) x‖ₑ ^ 2
  let A₀ (x : ℝ) := (a x : ℝ≥0∞) * ‖f x‖ₑ ^ 2
  let C₀ (x : ℝ) := (b x : ℝ≥0∞) * ‖g x‖ₑ ^ 2
  have heat_meas (t : ℝ) : Continuous (heatWeight t) := by
    exact ENNReal.continuous_ofReal.comp (by fun_prop)
  have hA (n : ℕ) : AEMeasurable (A n) μ :=
    ((heat_meas _).measurable.comp_aemeasurable ha).mul
      ((Lp.aestronglyMeasurable f).enorm.pow_const 2)
  have hC (n : ℕ) : AEMeasurable (C n) μ :=
    ((heat_meas _).measurable.comp_aemeasurable hb).mul
      ((Lp.aestronglyMeasurable (gs _)).enorm.pow_const 2)
  have hA₀ : AEMeasurable A₀ μ :=
    ha.coe_nnreal_ennreal.mul ((Lp.aestronglyMeasurable f).enorm.pow_const 2)
  have hsum : ∀ᵐ x ∂μ, Tendsto (fun n => A n x + C n x) atTop (𝓝 (A₀ x + C₀ x)) := by
    filter_upwards [hpoint] with x hx
    have hfa := (heatWeight_tendsto (a x)).comp (hγright.comp hidx)
    have hfb := (heatWeight_tendsto (b x)).comp (hγright.comp hidx)
    have hna : Tendsto (fun n => A n x) atTop (𝓝 (A₀ x)) :=
      ENNReal.Tendsto.mul_const hfa (Or.inr (ENNReal.pow_ne_top enorm_ne_top))
    have hnb : Tendsto (fun n => C n x) atTop (𝓝 (C₀ x)) :=
      ENNReal.Tendsto.mul hfb (Or.inr (ENNReal.pow_ne_top enorm_ne_top))
        (ENNReal.Tendsto.pow hx.enorm) (Or.inr ENNReal.coe_ne_top)
    exact hna.add hnb
  change (∫⁻ x, A₀ x ∂μ) + (∫⁻ x, C₀ x ∂μ) ≤ _
  rw [← lintegral_add_left' hA₀]
  calc
    _ = ∫⁻ x, liminf (fun n => A n x + C n x) atTop ∂μ :=
      lintegral_congr_ae (hsum.mono fun _ hx => hx.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ x, A n x + C n x ∂μ) atTop :=
      lintegral_liminf_le' fun n => (hA n).add (hC n)
    _ = liminf E atTop := by
      have heq (n : ℕ) : (∫⁻ x, A n x + C n x ∂μ) = E (idx n) :=
        lintegral_add_left' (hA n) _
      simp only [heq]
      exact (hE.comp hks.tendsto_atTop).liminf_eq

end
end D5.S3.Analytic.Fourier.HeatDifferenceMoments
