/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SingleCutoffChart
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SingleCutoffChart
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Uniform clipping loss and angular comparison in a single depth sublevel. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.ChartWindow
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRate
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointGeometry
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.BandRate
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.ChartRates
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FixedReference
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.PolarShell
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.VolumeReduction
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.FaceMinimumChartVolume
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ClippingRadius
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SingleCutoffChart

noncomputable section

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.ChartWindow

open Filter Set
open scoped Topology ENNReal
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap QuarticDepthInfima WeightedCappedLimit
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactBranchJointGeometry MovingCapWeakGap.ContactBranchDisagreementVolume
open MovingCapWeakGap.ContactBranchDisagreementCoefficient MovingCapWeakGap.ContactRegularity MovingCapWeakGap.ContactSublevelVolume
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open MovingCapWeakGap.ContactSignedDensity
open Set Filter Topology
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile MovingCapWeakGap.ContactSublevelVolume
open MovingCapWeakGap.ContactDeficit MovingCapWeakGap.CenteredRate.ReferenceRates
open MovingCapWeakGap.ContactFace.UpperFaceMinimum MovingCapWeakGap.ContactBranchDisagreementVolume
open Set MeasureTheory Filter Real Topology
open FixedCapAnchorRadial FixedCapWeakGap QuarticDepthInfima WeightedCappedLimit JointDirectionReduction
open MovingCapWeakGap.ContactBranchDisagreementVolume MovingCapWeakGap.ContactBranchDisagreementCoefficient
open MovingCapWeakGap.ContactSignedDensity MovingCapWeakGap.ContactBranchJointGeometry MovingCapWeakGap.ContactBranchVariableGeometry
open MovingCapWeakGap.ContactOptimizerInvariantLaw
open scoped symmDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.ChartRates
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.VolumeReduction
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.PolarShell
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRate

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.BandRate
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FixedReference

open MovingCapWeakGap.ContactBranchActiveRateGeometry

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.BandRate

theorem actual_cutoff_clipping_on_filter
    {I : Type*} {F : Filter I} [F.IsCountablyGenerated]
    {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3 * leadingGap rho 1 / (2 * anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    {t w d e b₂ m : I → ℝ} {x : I → ℝ × ℝ}
    {L A c₀ : ℝ} (hL : 0 ≤ L) (_hA : 0 ≤ A) (hc₀ : 0 < c₀)
    {K : ℝ} (hK : 0 ≤ K) (he : Tendsto e F (𝓝 0))
    (hNear : ∀ᶠ i in F, 0 < t i ∧ 0 < d i ∧ t i ≤ e i ∧ d i ≤ e i ∧
      |w i - k| ≤ K * e i ∧ ‖x i - (k, k)‖ ≤ K * e i ∧ movingGradient rho ((t i, w i), x i) = 0)
    (hX : ∀ᶠ i in F,
      let dir := movingJointDirection rho (capAt rho (t i, w i)) (w i) (t i, x i)
      (depths (t i, x i), dir) ∈ cappedUnitDirections ∧
        contactHessian rho (t i, w i) (depths (t i, x i), dir) = contactInfimum rho (t i, w i)) :
    let H := 5 * anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H * D / (H + D)
    (∀ᶠ i in F, 1 / 2 ≤ ((x i).2 - (x i).1) / d i) →
    (∀ᶠ i in F, |b₂ i - a| ≤ A * e i ∧
      b₂ i - normalizedReferenceExcess rho (w i) (t i, x i, (m i, m i)) / (d i)^2 ≤ L * (t i)^2) →
    (∀ B : ℝ, ∀ᶠ i in F, ∀ q : ℝ × ℝ, ‖q‖ ≤ B →
      q.1 - q.2 = ((x i).2 - (x i).1) / d i →
      c₀ * (((x i).1 + d i * q.1 - m i) / d i)^2 ≤
        (normalizedReferenceExcess rho (w i) (t i, x i, x i + d i • q) -
          normalizedReferenceExcess rho (w i) (t i, x i, (m i, m i))) / (d i)^2) →
    ∃ R > 0, ∃ C ≥ 0, ∃ J ≥ 0, ∀ᶠ i in F,
      let dir := movingJointDirection rho (capAt rho (t i, w i)) (w i) (t i, x i)
      let V := volume.real (branchDisagreementEvent rho (w i) ((d i)^2 * b₂ i) dir (t i))
      let Disk := {q : ℝ × ℝ | H * q.1^2 + D * q.2^2 ≤ R^2}
      let sample (q : ℝ × ℝ) := x i + d i • q
      let E (q : ℝ × ℝ) := normalizedReferenceExcess rho (w i) (t i, x i, sample q) / (d i)^2
      let g (q : ℝ × ℝ) := rotatedSeparation rho (w i) (t i, x i, sample q)
      let c (q : ℝ × ℝ) := scaledRotatedMixed rho (w i) (t i, x i, sample q) / d i
      let U (q : ℝ × ℝ) := √((g q)^2 + 4 * (t i)^4 * (d i)^2 * (c q)^2)
      let W (q : ℝ × ℝ) := 4 * |c q| / U q
      let φ (z : (ℝ × ℝ) × ℝ) := E z.1 - (t i)^2 * (2*(c z.1)^2/(U z.1+g z.1)) * (1-z.2^2)
      let ν := (volume : Measure ℝ).restrict (Icc (0:ℝ) 1)
      let uncut := {q : (ℝ × ℝ) × ℝ | q.1 ∈ Disk ∧ q.2 ∈ Icc (0:ℝ) 1 ∧ φ q < b₂ i}
      |∫ q in uncut \ {q | q.1.1-q.1.2 ≤ ((x i).2-(x i).1)/d i}, W q.1 ∂(volume.prod ν)| ≤ C*(t i)^3 ∧
      |V / (t i * (d i)^3) - ∫ q, uncut.indicator (fun q => W q.1) q ∂volume.prod ν| ≤
        C * (t i)^3 + J * (d i)^2 * (t i)^2 := by
  intro H D a hCap hBand hGrowth
  obtain ⟨R,hR,C,hC,J,hJ,h⟩ :=
    D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ClippingRadius.actual_cutoff_clipping_with_radius_on_filter
      hRoot hk hL _hA hc₀ hK he hNear hX hCap hBand hGrowth
  exact ⟨R,(sqrt_nonneg a).trans_lt hR,C,hC,J,hJ,h⟩


end
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SingleCutoffChart
