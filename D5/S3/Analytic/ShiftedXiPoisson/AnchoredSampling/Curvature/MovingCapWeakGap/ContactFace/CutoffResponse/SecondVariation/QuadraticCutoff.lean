/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/QuadraticCutoff
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/QuadraticCutoff
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: The signed cutoff volume has a quadratic expansion on each fixed contact ray. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecantRate
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ChartMass
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ClippingRadius
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.ChartWindow
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointGeometry
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.FaceMinimumChartVolume
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.ChartRates
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.VolumeReduction
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.PolarShell
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRate
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FixedReference
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.BandRate
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ReferenceChart
import Mathlib.Tactic
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Taylor.Coefficient
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.FaceLevel
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.ContactRatio
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.PolarMass

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.QuadraticCutoff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.GapRegularity D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.ReferenceWindowSecant


open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecantRate D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.FaceLevel D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.ContactRatio D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.PolarMass

section
open Filter Set Real
open scoped Topology ContDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapAnchorRadial FixedCapWeakGap QuarticDepthInfima WeightedCappedLimit JointDirectionReduction
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ChartMass
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TransverseCoefficient
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeCoefficient

noncomputable section

private theorem first_jet_of_quadratic_approximation
    {f g : ℝ → ℝ} {a b : ℝ} (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0)
    (hErr : Tendsto (fun t => (f t-g t)/t^2) (𝓝[>] 0) (𝓝 0)) :
    f 0 = g 0 ∧ a = b := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hUnequal : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≠ 0 :=
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioi 0 from self_mem_nhdsWithin).mono fun t ht => (show 0 < t from ht).ne'
  have hVal : Tendsto (fun t => f t-g t) (𝓝[>] 0) (𝓝 0) := by
    refine (by simpa only [zero_mul] using hErr.mul (ht.pow 2) :
      Tendsto (fun t => (f t-g t)/t^2*t^2) (𝓝[>] 0) (𝓝 0)).congr' ?_
    filter_upwards [hUnequal] with t ht
    exact div_mul_cancel₀ _ (pow_ne_zero _ ht)
  have h₀ := sub_eq_zero.mp (tendsto_nhds_unique
    (hf.continuousAt.continuousWithinAt.tendsto.sub hg.continuousAt.continuousWithinAt.tendsto) hVal)
  have hFirst : Tendsto (fun t => (f t-g t)/t) (𝓝[>] 0) (𝓝 0) := by
    refine (by simpa only [zero_mul] using hErr.mul ht :
      Tendsto (fun t => (f t-g t)/t^2*t) (𝓝[>] 0) (𝓝 0)).congr' ?_
    filter_upwards [hUnequal] with t ht
    field_simp
  have hSlope := (hf.sub hg).tendsto_slope_zero_right
  have hFirst' : Tendsto (fun t => (f t-g t)/t) (𝓝[>] 0) (𝓝 (a-b)) := by
    change Tendsto (fun t => t⁻¹ • ((f - g) (0 + t) - (f - g) 0)) (𝓝[>] 0) (𝓝 (a-b)) at hSlope
    simpa only [Pi.sub_apply,zero_add,h₀,sub_self,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm] using hSlope
  exact ⟨h₀, sub_eq_zero.mp (tendsto_nhds_unique hFirst' hFirst)⟩

private theorem actual_smooth_polar_mass_on_ray_has_closed_jet
    {rho k slope S : ℝ} {W b B : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ} {τ : ℝ × ℝ → ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 1 W 0)
    (hx₀ : x (0,k) = (k,k)) (hx : ContDiffAt ℝ 1 x (0,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0)
    (hτ₀ : τ (0,k) = 1) (hτ : ContDiffAt ℝ 1 τ (0,k))
    (hMatch : ∀ᶠ p in 𝓝 (0,k), p.2 ≠ W p.1 → ((x p).2-(x p).1)/(p.2-W p.1) = τ p)
    (hB : ContDiffAt ℝ 2 B 0) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    let u := D/(H+D)
    let G := jointSeparation rho (0,k,k)
    let C₀ := 32*k*(√a)^3/(3*G*√H)
    let α := 7*anchorScaleCoefficient rho 1-rho*deriv (fun r => anchorScaleCoefficient r 1) rho
    let γ := 2*leadingGap rho 1-rho*deriv (fun r => leadingGap r 1) rho
    let E := k*α-3*γ/(2*k^4)
    let face (z : (ℝ × ℝ) × ℝ) :=
      energyAverage rho ((z.1.1,z.1.2,x z.1),z.1.2-W z.1.1,(z.2,z.2-τ z.1))
    √a < S → b 0 = a → HasDerivAt b (fderiv ℝ face ((0,k),u) ((1,slope),0)) 0 →
    Tendsto (fun t => (actualPolarMass rho S W x ((t,k+slope*t),b t)-B t)/t^2)
      (𝓝[>] 0) (𝓝 0) →
    B 0 = C₀ ∧ HasDerivAt B (C₀*(4*k-3*E/(H+D)+2*(deriv W 0)*u^2/k) -
      slope*(2*C₀*u^2/k)) 0 := by
  intro H D a u G C₀ α γ E face hS hb₀ hb hErr
  let Bf := (fderiv ℝ face ((0,k),u)).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)
  let M := actualPolarMass rho S W x
  let M₀ := (fderiv ℝ M ((0,k),a)).comp ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod Bf)
  have hMass := actual_fixed_interval_polar_mass_hasFDerivAt hRoot hk hW₀ hW hx₀ hx hS
  have hVal : M ((0,k),a) = C₀ := hMass.2.2.2.1
  have hM := hMass.2.2.2.2.differentiableAt.hasFDerivAt
  have hLine : HasDerivAt (fun t : ℝ => ((t,k+slope*t),b t)) ((1,slope), Bf (1,slope)) 0 := by
    have hRay : HasDerivAt (fun t : ℝ => (t,k+slope*t)) (1,slope) 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).prodMk (((hasDerivAt_id (0:ℝ)).const_mul slope).const_add k)
    exact hRay.prodMk hb
  have hAt : (((0:ℝ),k),a) = ((0,k+slope*0),b 0) := by simp [hb₀]
  have hPath : HasDerivAt (fun t => M ((t,k+slope*t),b t)) (M₀ (1,slope)) 0 :=
    hM.comp_hasDerivAt_of_eq 0 hLine hAt
  have hXline := (MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeEnergy.stationary_contact_germ
    hRoot hk hx₀ hx.continuousAt hStat).2
  have hTime : M₀ (1,0) = C₀*(4*k-3*E/(H+D)+2*(deriv W 0)*u^2/k) :=
    actual_time_cutoff_coefficient hRoot hk hW₀ hW hx₀ hx.continuousAt hStat hτ hMatch hS
  have hTrans : M₀ (0,1) = -2*C₀*u^2/k :=
    actual_transverse_cutoff_coefficient hRoot hk hW₀ hW hx hXline hStat hτ₀ hτ hMatch hS
  have hSplit : ((1,slope) : ℝ × ℝ) = (1,0) + slope • ((0,1) : ℝ × ℝ) := by simp
  have hCoef : M₀ (1,slope) = C₀*(4*k-3*E/(H+D)+2*(deriv W 0)*u^2/k) - slope*(2*C₀*u^2/k) := by
    rw [hSplit,map_add,map_smul,smul_eq_mul,hTime,hTrans]
    ring
  have hB' := (hB.differentiableAt (by norm_num)).hasDerivAt
  obtain ⟨hv,hd⟩ := first_jet_of_quadratic_approximation hPath hB' hErr
  rw [← hCoef,hd]
  exact ⟨hv.symm.trans (by simpa [hAt] using hVal),hB'⟩
end
end

section
open Filter Set Asymptotics
open scoped Topology ContDiff

private theorem second_order_germ_taylor {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) :
    Tendsto (fun t => (f t - (f 0 + deriv f 0*t + (iteratedDeriv 2 f 0/2)*t^2))/t^2)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨r, hr, hBall⟩ := Metric.eventually_nhds_iff_ball.mp (hf.eventually (by simp))
  let J := Metric.ball (0:ℝ) r
  have hJ : J ∈ 𝓝 (0:ℝ) := Metric.ball_mem_nhds 0 hr
  have h0 : 0 ∈ J := Metric.mem_ball_self hr
  have hC : Convex ℝ J := convex_ball _ _
  have hUnique : UniqueDiffOn ℝ J := Metric.isOpen_ball.uniqueDiffOn
  have hOn : ContDiffOn ℝ 2 f J := fun t ht => (hBall t ht).contDiffWithinAt
  have hT := (taylor_isLittleO hC h0 (n := 2) hOn)
  have hFilter : 𝓝[>] (0:ℝ) ≤ 𝓝[J] 0 := by
    rw [nhdsWithin_eq_nhds.mpr hJ]
    exact nhdsWithin_le_nhds
  have hPoly (t : ℝ) : taylorWithinEval f 2 J 0 t =
      f 0+deriv f 0*t+(iteratedDeriv 2 f 0/2)*t^2 := by
    have hDeriv := derivWithin_of_mem_nhds (f := f) hJ
    have hDeriv₂ := iteratedDerivWithin_eq_iteratedDeriv hUnique hf h0
    rw [taylor_within_apply,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one]
    norm_num [iteratedDerivWithin_one, hDeriv, hDeriv₂, smul_eq_mul]
    ring
  have hR : (fun t => f t - (f 0 + deriv f 0*t + (iteratedDeriv 2 f 0/2)*t^2)) =o[𝓝[>] 0]
      fun t => t^2 := by
    simpa only [hPoly,sub_zero] using hT.mono hFilter
  exact hR.tendsto_div_nhds_zero
end
section
set_option maxHeartbeats 3000000
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.ChartWindow

open Filter Set
open scoped Topology ENNReal ContDiff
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

open Asymptotics
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeEnergy
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeCoefficient (cutoff_contact_curve_slope)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ChartMass D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ClippingRadius

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ReferenceChart
theorem actual_cutoff_quadratic_expansion_with_series :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (cap, weight, depth, direction) := input
      lineHessian (normalizeCost 1 0 weight cap) depth direction
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let k := (3 * leadingGap rho 1 / (2 * anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let H := 5 * anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    let G := jointSeparation rho (0,k,k)
    let C₀ := 32*k*(√a)^3/(3*G*√H)
    let α := 7*anchorScaleCoefficient rho 1-rho*deriv (fun r => anchorScaleCoefficient r 1) rho
    let γ := 2*leadingGap rho 1-rho*deriv (fun r => leadingGap r 1) rho
    let E₁₂ := k*α-3*γ/(2*k^4)
    let s := (k^2*α+γ/k^3)/(2*D)-k^2
    let At := C₀*(4*k-3*E₁₂/(H+D)+2*s*(D/(H+D))^2/k)
    let Aw := -2*C₀*(D/(H+D))^2/k
    let B₁ := 16*k*√a/(G*√H)
    let energy (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho p, p.1^5, y.1, y.2)
    let Q (p : ℝ × ℝ) := sInf (energy p '' cappedUnitDirections)
    ∃ (W : ℝ → ℝ) (R T : ℝ), W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ 0 < R ∧ 0 < T ∧
      (∀ t w : ℝ, 0 < t → t < T → |w - k| < T →
        (∃ y ∈ cappedUnitDirections, energy (t, w) y = Q (t, w) ∧
          ∀ z ∈ cappedUnitDirections, energy (t, w) z = Q (t, w) →
            z.1 = y.1 ∧ (z.1.2 = 1 ↔ w ≤ W t)) ∧
        ∀ y ∈ cappedUnitDirections, energy (t, w) y = Q (t, w) → W t < w →
          let E (r : ℝ) := normalizedReferenceExcess rho w (t, scaledDepth t y.1, (r, r))
          ∃ m ∈ Ioo (k - R) (k + R), IsMinOn E (Icc (k - R) (k + R)) m ∧
            ∀ r ∈ Icc (k - R) (k + R), E r = E m → r = m) ∧
      HasDerivAt W s 0 ∧ ∀ slope : ℝ,
        ∃ (B₀ : ℝ) (Wc : ℝ → ℝ) (x : ℝ × ℝ → ℝ × ℝ) (b : ℝ → ℝ),
        Wc 0 = k ∧ ContDiffAt ℝ 2 Wc 0 ∧ (∀ᶠ t in 𝓝[>] 0, W t = Wc t) ∧
        x (0,k) = (k,k) ∧ ContDiffAt ℝ 2 x (0,k) ∧
        (∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0) ∧
        (∀ᶠ t in 𝓝 0, (x (t,Wc t)).2 = (x (t,Wc t)).1) ∧
        b 0 = a ∧ ContDiffAt ℝ 2 b 0 ∧
        (let mass := fixedSignPolarMassOnRay rho k slope (√a+1) Wc x b
         ContDiffAt ℝ 2 mass 0 ∧ B₀ = iteratedDeriv 2 mass 0/2) ∧
        (slope ≠ s → B₀ = NymanTaylor.reducedQuadraticCoefficient rho k s slope) ∧
        ∀ L ε : ℝ, 0 < L → 0 < ε → ∃ δ > 0, δ ≤ T ∧
          ∀ t : ℝ, 0 < t → t < δ →
          let w := k+slope*t
          W t < w →
          ∀ y ∈ cappedUnitDirections, energy (t,w) y = Q (t,w) →
            let x := scaledDepth t y.1
            let d := w-W t
            let E (r : ℝ) := normalizedReferenceExcess rho w (t,x,(r,r))
            ∀ m ∈ Icc (k-R) (k+R), IsMinOn E (Icc (k-R) (k+R)) m →
              E m/d^2 = b t ∧
              ∀ ell ∈ Icc (-L) L,
                let gate := contactSamples (energy (t,w)) y.2 (Q (t,w)+t^2*E m+t^4*d^2*ell)
                let P := branchGate t (fun β => arcsin (t*β)) gate
                let N := branchGate t (fun β => π-arcsin (t*β)) gate
                |volume.real (P ∆ N)/(t*d^3)-(C₀+(At+slope*Aw)*t+(B₀+B₁*ell)*t^2)| ≤ ε*t^2 := by
  intro readH rho hRoot k H D a G C₀ α γ E₁₂ s At Aw B₁ energy Q
  obtain ⟨hRho, _, _, _, hk, _⟩ := moving_stationary_branch hRoot (k := k) rfl
  obtain ⟨W, R, K, hW₀, hW, hR, hK, hRef⟩ := actual_cutoff_reference_window hRoot
  obtain ⟨T, hT, hWindow⟩ := Metric.eventually_nhds_iff_ball.mp hRef
  refine ⟨W, R, T, hW₀, hW, hR, hT, ?_, ?_⟩
  · intro t w ht htT hw
    have hp : (t, w) ∈ Metric.ball ((0, k) : ℝ × ℝ) T := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos ht]
      exact ⟨htT, hw⟩
    refine ⟨(hWindow (t, w) hp ht).1, ?_⟩
    intro y hy hQ hAbove E
    obtain ⟨_, _, _, m, hm, hMin, hUnique, _⟩ := (hWindow (t, w) hp ht).2 y hy hQ hAbove
    exact ⟨m, hm, hMin, hUnique⟩
  obtain ⟨_, hScale, _, hD, _, hBalance, _, _, branch, hBranch₀, hBranch, hStationary, hUniqueBranch, hZero⟩ :=
    moving_stationary_branch hRoot (k := k) rfl
  obtain ⟨W', hW'₀,hW',hRootW,hOpt⟩ :=
    moving_contact_curve hRoot hk hScale hBalance rfl hBranch₀ hBranch hStationary hUniqueBranch hZero
  have hCuts : ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 → (p.2 ≤ W p.1 ↔ p.2 ≤ W' p.1) := by
    filter_upwards [hRef,hOpt] with p hRef hOpt ht
    obtain ⟨v, dir, hv, hvQ, hAct, hAll⟩ := hOpt ht
    obtain ⟨y, hy, hyQ, hAllRef⟩ := (hRef ht).1
    exact (hAllRef (v,dir) hv hvQ).2.symm.trans hAct
  have hWRight : Tendsto W (𝓝[>] 0) (𝓝 k) := by
    rw [← show W 0 = k from hW₀]
    exact hW.continuousAt.continuousWithinAt
  have hW'Right : Tendsto W' (𝓝[>] 0) (𝓝 k) := hW'₀ ▸ hW'.continuousAt.continuousWithinAt
  have hWMatch := nearby_lower_cuts_eq hWRight hW'Right hCuts

  have gapSmooth : ContDiffAt ℝ 3 (fun p => (branch p).2-(branch p).1) (0,k) := by
    have hb := stationary_contact_germ_three hRoot (k := k) rfl hBranch₀
      hBranch.continuousAt hStationary
    exact hb.snd.sub hb.fst
  obtain ⟨τ,hτ,_,hQuot⟩ := contact_gap_ratio_extension (.inr rfl) gapSmooth hW' hW'₀
    (hRootW.mono fun _ h => sub_eq_zero.mpr h)
  have hτ₀ := contact_ratio_at_zero hW'₀ hτ.continuousAt hZero hQuot
  have hW'₁ : ContDiffAt ℝ 1 W' 0 := hW'.of_le (by norm_num)
  have hSlope : deriv W' 0 = s := cutoff_contact_curve_slope hRoot (k := k) rfl hW'₀
    hW'₁.differentiableAt_one hBranch₀ hBranch hStationary hRootW
  have hUSlope : HasDerivAt W' s 0 := hSlope ▸ hW'₁.differentiableAt_one.hasDerivAt
  have hWWithin : HasDerivWithinAt W s (Ioi 0) 0 :=
    hUSlope.hasDerivWithinAt.congr_of_eventuallyEq hWMatch (hW₀.trans hW'₀.symm)
  have hDerivW : HasDerivAt W (deriv W 0) 0 :=
    (hW.differentiableAt (by norm_num)).hasDerivAt
  have hDerivEq : deriv W 0 = s :=
    (hDerivW.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
      (hWWithin.derivWithin (uniqueDiffWithinAt_Ioi 0))
  refine ⟨hDerivEq ▸ hDerivW,?_⟩
  intro slope
  let S₀ := √a+1
  let M := actualPolarMass rho S₀ W' branch
  let Y := (ℝ × ℝ) × (ℝ × ℝ)
  let I := (ℝ × ℝ) × Y × ℝ
  let p (i : I) := i.1
  let t (i : I) := (p i).1
  let w (i : I) := (p i).2
  let y (i : I) := i.2.1
  let m (i : I) := i.2.2
  let l (_ : I) : ℝ := 0
  let x (i : I) := scaledDepth (t i) (y i).1
  let d (i : I) := w i - W (t i)
  let e (i : I) := t i + d i + |w i - k|
  let Interval := Icc (k - R) (k + R)
  let E (i : I) (r : ℝ) := normalizedReferenceExcess rho (w i) (t i, x i, (r, r))
  let attains (i : I) := y i ∈ cappedUnitDirections ∧ contactHessian rho (p i) (y i) = contactInfimum rho (p i)
  let Sref : Set I := {i | 0 < t i ∧ 0 < d i ∧ attains i ∧ m i ∈ Interval ∧ IsMinOn (E i) Interval (m i) ∧
    l i ∈ Icc (-(1:ℝ)) 1}
  let S : Set I := {i ∈ Sref | w i = k+slope*t i}
  let F := comap p (𝓝 ((0, k) : ℝ × ℝ)) ⊓ 𝓟 S
  let _ : F.IsCountablyGenerated := by dsimp [F]; infer_instance
  have hp : Tendsto p F (𝓝 (0, k)) := tendsto_comap.mono_left inf_le_left
  have hSD : ∀ᶠ i in F, i ∈ S :=
    (show ∀ᶠ i in 𝓟 S, i ∈ S from mem_principal_self _).filter_mono inf_le_right
  have hS : ∀ᶠ i in F, i ∈ Sref := hSD.mono fun _ h => h.1
  have hRay : ∀ᶠ i in F, w i = k+slope*t i := hSD.mono fun _ h => h.2
  let b (ell : ℝ) (i : I) := E i (m i)/(d i)^2+(t i)^2*ell
  let dir (i : I) := movingJointDirection rho (capAt rho (t i,w i)) (w i) (t i,x i)
  let V (ell : ℝ) (i : I) :=
    volume.real (branchDisagreementEvent rho (w i) ((d i)^2*b ell i) (dir i) (t i))
  obtain ⟨ht,hw,hd,he,hClose,hCapRatio,hBound,hLocal,hBand,hNear,hAgree,S₁,hS₁,C,hC,J,hJ,hModel⟩ :=
    actual_cutoff_data_on_filter hRoot (k := k) rfl hK (show (0:ℝ) < 1 by norm_num) hW₀ hW.continuousAt
      (m := m) (y := y) (l := l) hp hRef hS
  change (∀ᶠ i in F, ∀ ell, V ell i = _) at hAgree
  have htRight : Tendsto t F (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨ht,hS.mono fun _ h => h.1⟩
  have hSameW : ∀ᶠ i in F, W (t i) = W' (t i) := htRight.eventually hWMatch
  have hSameX : ∀ᶠ i in F, x i = branch (p i) := by
    filter_upwards [(hp.prodMk_nhds hClose).eventually hUniqueBranch,hLocal] with i h hl
    exact (h.mp hl.2.2.1).symm
  have haDiff : 0 < H+D := add_pos (mul_pos (by norm_num) hScale) hD
  have hu : Tendsto (fun i => (m i-(x i).1)/d i) F (𝓝 (D/(H+D))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hProd : Tendsto (fun i => K*(t i+|w i-k|)+|D/(H+D)| *
        |((x i).2-(x i).1)/d i-1|) F (𝓝 0) := by
      have hD := ((hCapRatio.sub_const 1).abs.const_mul |D/(H+D)|)
      simpa using hBound.add hD
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ hProd
    filter_upwards [hLocal,hS] with i hi hs
    let mid := (H*(x i).1+D*(x i).2)/(H+D)
    have hd₀ : 0 < d i := hs.2.1
    have hLin : (m i-(x i).1)/d i-D/(H+D) =
        (m i-mid)/d i + (D/(H+D))*(((x i).2-(x i).1)/d i-1) := by
      dsimp [mid]
      field_simp [haDiff.ne',hd₀.ne']
      ring
    rw [Real.norm_eq_abs,hLin]
    refine (abs_add_le ..).trans ?_
    rw [abs_div,abs_of_pos hd₀,abs_mul]
    exact add_le_add ((div_le_iff₀ hd₀).mpr hi.2.2.2.2.2.2) le_rfl

  let face (z : (ℝ × ℝ) × ℝ) :=
    energyAverage rho ((z.1.1,z.1.2,branch z.1),z.1.2-W' z.1.1,(z.2,z.2-τ z.1))
  let ray (t : ℝ) := (t,k+slope*t)
  let rayDistance (t : ℝ) := (ray t).2-W' t
  let rayEnergy (t r : ℝ) := normalizedReferenceExcess rho (ray t).2 (t,branch (ray t),(r,r))
  let faceRemainder (B : ℝ → ℝ) :=
    Asymptotics.IsLittleO (𝓝 0)
      (fun t => B t-(a+NymanTaylor.faceCoefficient rho k s slope 1 0*t+
        NymanTaylor.faceValueQuadratic rho k s slope*t^2)) (fun t => t^2)
  have hFaceLevel : ∃ B : ℝ → ℝ, B 0 = a ∧ ContDiffAt ℝ 2 B 0 ∧
      HasDerivAt B (fderiv ℝ face ((0,k),D/(H+D)) ((1,slope),0)) 0 ∧
      (slope ≠ s → faceRemainder B) ∧
      ∀ {I : Type} {l : Filter I} {t m : I → ℝ},
        Tendsto t l (𝓝 0) →
        Tendsto (fun i => (m i-(branch (ray (t i))).1)/rayDistance (t i)) l (𝓝 (D/(H+D))) →
        (∀ᶠ i in l, rayDistance (t i) ≠ 0 ∧
          movingGradient rho (ray (t i),branch (ray (t i))) = 0 ∧
          ((branch (ray (t i))).2-(branch (ray (t i))).1)/rayDistance (t i) = τ (ray (t i)) ∧
          IsMinOn (rayEnergy (t i)) (Icc (k-R) (k+R)) (m i)) →
        ∀ᶠ i in l, rayEnergy (t i) (m i)/(rayDistance (t i))^2 = B (t i) := by
    by_cases hEq : slope = s
    · obtain ⟨B,hB₀,hB,hB',hRule⟩ := actual_face_level_smooth_on_ray
        (slope := slope) hRoot (k := k) rfl hR hW'₀ hW' hBranch₀ hBranch hτ₀ hτ
      exact ⟨B,hB₀,hB,hB',fun hNe => (hNe hEq).elim,hRule⟩
    · obtain ⟨B,hB₀,hB,hB',hTaylor,hRule⟩ := NymanTaylor.actual_face_level_polynomial_on_ray
        (slope := slope) hRoot (k := k) rfl hR hW'₀ hW' hUSlope hEq
        hBranch₀ hBranch hStationary hRootW hτ₀ hτ hQuot
      exact ⟨B,hB₀,hB,hB',fun _ => hTaylor,hRule⟩
  obtain ⟨Bf,hBf₀,hBf,hBfDeriv,hBfTaylor,hBfRule⟩ := hFaceLevel
  have hPath : ∀ᶠ i in F, p i = (t i,k+slope*t i) :=
    hRay.mono fun _ hi => Prod.ext rfl hi
  have hCoords :
      ∀ᶠ i in F, x i = branch (t i,k+slope*t i) ∧ d i = k+slope*t i-W' (t i) := by
    filter_upwards [hSameW,hSameX,hPath] with i hW hX hP
    refine ⟨hX.trans (congrArg branch hP),?_⟩
    change (p i).2-W (t i) = _
    rw [hP,hW]
  have hFaceEq : ∀ᶠ i in F, b (l i) i = Bf (t i) := by
    have hCoordLimit := hu.congr' (by
      filter_upwards [hCoords] with i hi
      rw [hi.1,hi.2])
    have hData :
        ∀ᶠ i in F, k+slope*t i-W' (t i) ≠ 0 ∧
          movingGradient rho ((t i,k+slope*t i),branch (t i,k+slope*t i)) = 0 ∧
          ((branch (t i,k+slope*t i)).2-(branch (t i,k+slope*t i)).1)/
            (k+slope*t i-W' (t i)) = τ (t i,k+slope*t i) ∧
          IsMinOn (fun r => normalizedReferenceExcess rho (k+slope*t i)
            (t i,branch (t i,k+slope*t i),(r,r))) (Icc (k-R) (k+R)) (m i) := by
      filter_upwards [hS,hPath,hCoords,hp.eventually hStationary,hp.eventually hQuot] with i hs hP hC hSt hQ
      have hd₀ : d i ≠ 0 := ne_of_gt hs.2.1
      have hwd : (p i).2-W' (p i).1 = d i := by
        rw [hC.2]
        exact congrArg (fun q : ℝ × ℝ => q.2-W' q.1) hP
      have hq := hQ (sub_ne_zero.mp (hwd.symm ▸ hd₀))
      rw [hP] at hSt hq
      refine ⟨hC.2 ▸ hd₀,hSt,hq,?_⟩
      have hw : w i = k+slope*t i := congrArg Prod.snd hP
      simpa only [E,hw,hC.1,Interval] using hs.2.2.2.2.1
    have hValue := hBfRule ht hCoordLimit hData
    filter_upwards [hValue,hCoords,hRay] with i hb hc hw
    simpa only [b,l,mul_zero,add_zero,E,hw,hc.1,hc.2] using hb
  let Bm := fixedSignPolarMassOnRay rho k slope S₀ W' branch Bf
  obtain ⟨hBm,hBmApprox⟩ := actual_polar_mass_smooth_approximation (slope := slope) (S := S₀)
    hRoot (k := k) rfl hW'₀ hW'
    hBranch₀ hBranch hStationary hBf hBf₀ (by dsimp [S₀]; linarith)
  obtain ⟨hv,hDeriv⟩ := actual_smooth_polar_mass_on_ray_has_closed_jet
    hRoot (k := k) rfl hW'₀ hW'₁ hBranch₀ (hBranch.of_le (by norm_num)) hStationary
    hτ₀ (hτ.of_le (by norm_num)) hQuot hBm (by dsimp [S₀]; linarith)
    hBf₀ hBfDeriv hBmApprox
  have hDerivative : deriv Bm 0 = At+slope*Aw := by
    rw [hDeriv.deriv,hSlope]
    dsimp only [At,Aw]
    ring
  let B₀ := iteratedDeriv 2 Bm 0/2
  have hB₀Series (hSlopeNe : slope ≠ s) :
      B₀ = NymanTaylor.reducedQuadraticCoefficient rho k s slope :=
    NymanTaylor.polar_quadratic_mass_matches_series hRoot (k := k) rfl hBranch hBranch₀ hStationary
      hW' hUSlope hW'₀ hSlopeNe hRootW hBf hBf₀ (hBfTaylor hSlopeNe)
      (show √a < S₀ by dsimp [S₀]; linarith)
  let polynomial (t : ℝ) := C₀+(At+slope*Aw)*t+B₀*t^2
  have hValue : Bm 0 = C₀ := hv
  have hTaylor : Tendsto (fun t => (Bm t-polynomial t)/t^2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [hValue,hDerivative,polynomial,B₀] using second_order_germ_taylor (f := Bm) hBm
  have hbVol : Tendsto (fun i => b (l i) i) F (𝓝 a) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (hBand.mono fun _ h => by simpa only [Real.norm_eq_abs] using h.1)
      (by simpa using he.const_mul (K+1))
  have hJoint := hp.prodMk_nhds hbVol
  have hPolar :=
    (actual_fixed_interval_polar_mass_hasFDerivAt hRoot (k := k) rfl
      hW'₀ (hW'.of_le (by norm_num)) hBranch₀ (hBranch.of_le (by norm_num)) hS₁).2.2.1
  have hRadiusMatch := actual_polar_mass_radius_independent hRoot (k := k) rfl
    hW'₀ (hW'.of_le (by norm_num)) hBranch₀ (hBranch.of_le (by norm_num))
    hS₁ (show √a < S₀ by dsimp [S₀]; linarith)
  let result (i : I) := V (l i) i/(t i * (d i)^3)
  have hTransfer : ∀ᶠ i in F, 0 ≤ t i ∧ 0 ≤ d i ∧ t i ≤ e i ∧ d i ≤ e i ∧
      |result i-M (p i,b (l i) i)| ≤ C*(t i)^3+J*(d i)^2*(t i)^2 := by
    filter_upwards [hModel,hSameW,hSameX,hNear,hJoint.eventually hPolar,hJoint.eventually hRadiusMatch]
      with i hMod hW hX hN hPol hRad
    obtain ⟨ht,hd,hte,hde,_,_,hStat⟩ := hN
    have hd' : (w i-W' (t i)) = d i := by simp [d,hW]
    have hPoly := hPol (by change w i-W' (t i) ≠ 0; rw [hd']; exact hd.ne')
      (by simpa only [← hX] using hStat)
    refine ⟨ht.le,hd.le,hte,hde,?_⟩
    have hM' := hMod.2
    dsimp only at hPoly hM' hRad
    change (p i).2-W' (p i).1 = d i at hd'
    rw [hd',← hX] at hPoly
    unfold M
    rw [← hRad,← hPoly]
    exact hM'

  have hNormErr : Tendsto (fun i => (result i-M (p i,b (l i) i))/(t i)^2) F (𝓝 0) := by
    have hh : Tendsto (fun i => |C| * t i + |J| * (d i)^2) F (𝓝 0) := by
      simpa using (ht.const_mul |C|).add ((hd.pow 2).const_mul |J|)
    refine squeeze_zero_norm' ?_ hh
    · filter_upwards [hTransfer,hS] with i h hs
      have htpos : 0 < t i := hs.1
      rw [Real.norm_eq_abs,abs_div,abs_of_pos (sq_pos_of_pos htpos),div_le_iff₀ (sq_pos_of_pos htpos)]
      refine h.2.2.2.2.trans ?_
      calc
        _ ≤ |C| *(t i)^3+|J| *((d i)^2*(t i)^2) := by
          rw [mul_assoc J]
          gcongr <;> exact le_abs_self _
        _ = (|C| *t i+|J| *(d i)^2)*(t i)^2 := by ring
  have hMassErr : Tendsto (fun i => (M ((t i,k+slope*t i),Bf (t i))-Bm (t i))/(t i)^2) F (𝓝 0) :=
    hBmApprox.comp htRight
  have hTot : Tendsto (fun i => (result i-Bm (t i))/(t i)^2) F (𝓝 0) := by
    apply (by simpa only [add_zero] using hNormErr.add hMassErr :
      Tendsto (fun i => (result i-M (p i,b (l i) i))/(t i)^2+
         (M ((t i,k+slope*t i),Bf (t i))-Bm (t i))/(t i)^2) F (𝓝 0)).congr'
    filter_upwards [hPath,hFaceEq] with i hp hf
    rw [hf,hp]
    ring
  have hFinal : Tendsto (fun i => (result i-polynomial (t i))/(t i)^2) F (𝓝 0) := by
    have hTaylorF : Tendsto (fun i => (Bm (t i)-polynomial (t i))/(t i)^2) F (𝓝 0) :=
      hTaylor.comp htRight
    refine (by simpa only [add_zero] using hTot.add hTaylorF :
      Tendsto (fun i => (result i-Bm (t i))/(t i)^2+(Bm (t i)-polynomial (t i))/(t i)^2)
        F (𝓝 0)).congr' (Eventually.of_forall fun i => by ring)
  refine ⟨B₀,W',branch,Bf,hW'₀,hW',hWMatch,hBranch₀,hBranch,hStationary,hRootW,
    hBf₀,hBf,⟨hBm,rfl⟩,hB₀Series,?_⟩
  intro L ε hL hε
  have hLim := (Metric.tendsto_nhds.mp hFinal (ε/2) (half_pos hε)).mono
    (fun i h => by simpa only [Real.dist_eq,sub_zero] using h)
  have hPredicate := Filter.eventually_comap.mp (Filter.eventually_inf_principal.mp (hLim.and (hAgree.and hFaceEq)))
  obtain ⟨r,hr,hBall⟩ := Metric.eventually_nhds_iff_ball.mp hPredicate
  obtain ⟨Csec,hCsec,δsec,hδsec,hSecant⟩ :=
    uniform_secant_rate_in_reference_window (rho := rho)
      hRoot hW₀ (hW.of_le (by norm_num)) hK hRef L hL
  have hDen : 0 < 1+|slope| := by positivity
  let threshold := ε/(2*(Csec*(1+|slope|)*L))
  have hThreshold : 0 < threshold := by dsimp [threshold]; positivity
  let r₀ := min r δsec
  let δ := min T (min (r₀/(1+|slope|)) threshold)
  have hδ : 0 < δ := by dsimp [δ,r₀]; positivity
  refine ⟨δ,hδ,min_le_left ..,?_⟩
  intro t₀ ht₀ htt w₀ hAbove y₀ hy₀ hyQ x₀ d₀ E₀ m₀ hm₀ hMin
  have htR : t₀ < r₀/(1+|slope|) :=
    htt.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hSmall := (lt_div_iff₀ hDen).mp htR
  have hSize : |w₀-k| = |slope| *t₀ := by
    dsimp only [w₀]
    rw [show k+slope*t₀-k = slope*t₀ by ring,abs_mul,abs_of_pos ht₀]
  have hProd := mul_nonneg (abs_nonneg slope) ht₀.le
  have htSmall : t₀ < r₀ := by nlinarith only [hSmall,hProd]
  have hwSmall : |w₀-k| < r₀ := by rw [hSize]; nlinarith only [hSmall,ht₀]
  have hp₀ : (t₀,w₀) ∈ Metric.ball ((0,k):ℝ × ℝ) r := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,abs_of_pos ht₀]
    exact ⟨htSmall.trans_le (min_le_left ..),hwSmall.trans_le (min_le_left ..)⟩
  let i : I := ((t₀,w₀),y₀,m₀)
  have hi : i ∈ S := ⟨⟨ht₀,sub_pos.mpr hAbove,⟨hy₀,hyQ⟩,hm₀,hMin,by
    change (0:ℝ) ∈ Icc (-1) 1
    norm_num⟩,rfl⟩
  obtain ⟨hLimit,hEq,hFace⟩ := hBall (t₀,w₀) hp₀ i rfl hi
  refine ⟨?_,?_⟩
  · simpa only [b,l,mul_zero,add_zero,E,Interval,i,p,t,w,y,m,d,x] using hFace
  intro ell hEll
  dsimp only [result] at hLimit
  rw [hEq (l i),abs_div,abs_of_pos (sq_pos_of_pos ht₀),div_lt_iff₀ (sq_pos_of_pos ht₀)] at hLimit
  simp only [l,mul_zero,add_zero,i,p,t,w,y,m,d,contactInfimum] at hLimit
  let V₀ (ell : ℝ) :=
    let gate := contactSamples (energy (t₀,w₀)) y₀.2 (Q (t₀,w₀)+t₀^2*E₀ m₀+t₀^4*d₀^2*ell)
    volume.real (branchGate t₀ (fun β => arcsin (t₀*β)) gate ∆
      branchGate t₀ (fun β => π-arcsin (t₀*β)) gate)
  change |V₀ ell/(t₀*d₀^3)-(C₀+(At+slope*Aw)*t₀+(B₀+B₁*ell)*t₀^2)| ≤ ε*t₀^2
  have hZero : |V₀ 0/(t₀*d₀^3)-polynomial t₀| ≤ (ε/2)*t₀^2 := by
    dsimp only [V₀]
    simp only [mul_zero,add_zero]
    exact hLimit.le
  have hεt : (ε/2)*t₀^2 ≤ ε*t₀^2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  by_cases hEll₀ : ell = 0
  · rw [hEll₀,mul_zero,add_zero]
    exact hZero.trans hεt
  have hδT : t₀ < δsec := htSmall.trans_le (min_le_right ..)
  have hδW : |w₀-k| < δsec := hwSmall.trans_le (min_le_right ..)
  have h0L : (0:ℝ) ∈ Icc (-L) L := ⟨by linarith,hL.le⟩
  have hRate : |(V₀ ell-V₀ 0)/(t₀^3*d₀^3*(ell-0))-B₁| ≤ Csec*(t₀+|w₀-k|) :=
    hSecant t₀ w₀ ht₀ hδT hδW hAbove y₀ hy₀ hyQ m₀ hm₀ hMin
      0 h0L ell hEll (Ne.symm hEll₀)
  let rSlope := (V₀ ell-V₀ 0)/(t₀^3*d₀^3*(ell-0))
  have hEq : V₀ ell/(t₀*d₀^3)-V₀ 0/(t₀*d₀^3)-B₁*ell*t₀^2 =
      (rSlope-B₁)*ell*t₀^2 := by
    dsimp only [rSlope]
    rw [sub_zero]
    field_simp [ht₀.ne',(sub_pos.mpr hAbove).ne',hEll₀]
    <;> ring
  have hRate' : |V₀ ell/(t₀*d₀^3)-V₀ 0/(t₀*d₀^3)-B₁*ell*t₀^2| ≤ (ε/2)*t₀^2 := by
    have htThreshold : t₀ < threshold := htt.trans_le ((min_le_right ..).trans (min_le_right ..))
    have hScaled : Csec*(1+|slope|)*L*t₀ ≤ ε/2 := by
      have h := (lt_div_iff₀ (show 0 < 2*(Csec*(1+|slope|)*L) by positivity)).mp htThreshold
      nlinarith only [h]
    rw [hEq,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg t₀)]
    refine mul_le_mul_of_nonneg_right
      ((mul_le_mul hRate (abs_le.mpr hEll) (abs_nonneg _) (by positivity)).trans ?_) (sq_nonneg _)
    rw [hSize]
    convert hScaled using 1 <;> ring
  have hSplit : V₀ ell/(t₀*d₀^3)-(C₀+(At+slope*Aw)*t₀+(B₀+B₁*ell)*t₀^2) =
      (V₀ 0/(t₀*d₀^3)-polynomial t₀) +
        (V₀ ell/(t₀*d₀^3)-V₀ 0/(t₀*d₀^3)-B₁*ell*t₀^2) := by
    dsimp only [polynomial]
    ring
  rw [hSplit]
  exact (abs_add_le ..).trans ((add_le_add hZero hRate').trans (by ring_nf; linarith))


theorem actual_cutoff_quadratic_expansion :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (cap, weight, depth, direction) := input
      lineHessian (normalizeCost 1 0 weight cap) depth direction
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let k := (3 * leadingGap rho 1 / (2 * anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let H := 5 * anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    let G := jointSeparation rho (0,k,k)
    let C₀ := 32*k*(√a)^3/(3*G*√H)
    let α := 7*anchorScaleCoefficient rho 1-rho*deriv (fun r => anchorScaleCoefficient r 1) rho
    let γ := 2*leadingGap rho 1-rho*deriv (fun r => leadingGap r 1) rho
    let E₁₂ := k*α-3*γ/(2*k^4)
    let s := (k^2*α+γ/k^3)/(2*D)-k^2
    let At := C₀*(4*k-3*E₁₂/(H+D)+2*s*(D/(H+D))^2/k)
    let Aw := -2*C₀*(D/(H+D))^2/k
    let B₁ := 16*k*√a/(G*√H)
    let energy (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho p, p.1^5, y.1, y.2)
    let Q (p : ℝ × ℝ) := sInf (energy p '' cappedUnitDirections)
    ∃ (W : ℝ → ℝ) (R T : ℝ), W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ 0 < R ∧ 0 < T ∧
      (∀ t w : ℝ, 0 < t → t < T → |w - k| < T →
        (∃ y ∈ cappedUnitDirections, energy (t, w) y = Q (t, w) ∧
          ∀ z ∈ cappedUnitDirections, energy (t, w) z = Q (t, w) →
            z.1 = y.1 ∧ (z.1.2 = 1 ↔ w ≤ W t)) ∧
        ∀ y ∈ cappedUnitDirections, energy (t, w) y = Q (t, w) → W t < w →
          let E (r : ℝ) := normalizedReferenceExcess rho w (t, scaledDepth t y.1, (r, r))
          ∃ m ∈ Ioo (k - R) (k + R), IsMinOn E (Icc (k - R) (k + R)) m ∧
            ∀ r ∈ Icc (k - R) (k + R), E r = E m → r = m) ∧
      HasDerivAt W s 0 ∧ ∀ slope : ℝ,
        ∃ (B₀ : ℝ) (Wc : ℝ → ℝ) (x : ℝ × ℝ → ℝ × ℝ) (b : ℝ → ℝ),
        Wc 0 = k ∧ ContDiffAt ℝ 2 Wc 0 ∧ (∀ᶠ t in 𝓝[>] 0, W t = Wc t) ∧
        x (0,k) = (k,k) ∧ ContDiffAt ℝ 2 x (0,k) ∧
        (∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0) ∧
        (∀ᶠ t in 𝓝 0, (x (t,Wc t)).2 = (x (t,Wc t)).1) ∧
        b 0 = a ∧ ContDiffAt ℝ 2 b 0 ∧
        (let mass := fixedSignPolarMassOnRay rho k slope (√a+1) Wc x b
         ContDiffAt ℝ 2 mass 0 ∧ B₀ = iteratedDeriv 2 mass 0/2) ∧
        ∀ L ε : ℝ, 0 < L → 0 < ε → ∃ δ > 0, δ ≤ T ∧
          ∀ t : ℝ, 0 < t → t < δ →
          let w := k+slope*t
          W t < w →
          ∀ y ∈ cappedUnitDirections, energy (t,w) y = Q (t,w) →
            let x := scaledDepth t y.1
            let d := w-W t
            let E (r : ℝ) := normalizedReferenceExcess rho w (t,x,(r,r))
            ∀ m ∈ Icc (k-R) (k+R), IsMinOn E (Icc (k-R) (k+R)) m →
              E m/d^2 = b t ∧
              ∀ ell ∈ Icc (-L) L,
                let gate := contactSamples (energy (t,w)) y.2 (Q (t,w)+t^2*E m+t^4*d^2*ell)
                let P := branchGate t (fun β => arcsin (t*β)) gate
                let N := branchGate t (fun β => π-arcsin (t*β)) gate
                |volume.real (P ∆ N)/(t*d^3)-(C₀+(At+slope*Aw)*t+(B₀+B₁*ell)*t^2)| ≤ ε*t^2 := by
  intro readH rho hRoot k H D a G C₀ α γ E₁₂ s At Aw B₁ energy Q
  obtain ⟨W,R,T,hW₀,hW,hR,hT,hRef,hSlope,hRay⟩ :=
    actual_cutoff_quadratic_expansion_with_series hRoot
  refine ⟨W,R,T,hW₀,hW,hR,hT,hRef,hSlope,?_⟩
  intro raySlope
  obtain ⟨B,Wc,x,b,hWc₀,hWc,hSame,hx₀,hx,hStat,hContact,hb₀,hb,hMass,_,hUniform⟩ :=
    hRay raySlope
  exact ⟨B,Wc,x,b,hWc₀,hWc,hSame,hx₀,hx,hStat,hContact,hb₀,hb,hMass,hUniform⟩

end
end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.QuadraticCutoff
