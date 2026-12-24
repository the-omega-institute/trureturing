/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Taylor/PolarChart
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Taylor coefficients of energy, mixed entry, and separation in the polar chart. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Taylor.FaceValue
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature.FiniteSum

open Filter Asymptotics
open scoped Topology ContDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapAnchorRadial FixedCapWeakGap
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactBranchDisagreementVolume MovingCapWeakGap.ContactBranchVariableGeometry
open MovingCapWeakGap.ContactFace.UpperFaceMinimum
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ChartMass
open MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.PolarFactors

namespace NymanTaylor
noncomputable section

def rayMixedPolynomial (rho k s slope : ℝ) (base direction ratioFactor : ℝ × ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  let E := spatialExpression rho k base
  spatialAveragePolynomial 6 1 0 ((MvPowerSeries.pderiv 6 E.2.1.series).truncTotal 3)
    (rayChartPolynomial rho k s slope direction ratioFactor)

def raySeparationPolynomial (rho k s slope : ℝ) (base direction ratioFactor : ℝ × ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  let E := spatialExpression rho k base
  MvPolynomial.bind₁ (rayChartPolynomial rho k s slope direction ratioFactor) (E.2.2.series.truncTotal 3)

private theorem sampleSegment_at_one (k : ℝ) (base : ℝ × ℝ) (y : Fin 7 → ℝ) :
    sampleSegment (chartInput k base y,1) = spatialInput k base y := by
  norm_num [sampleSegment,sampleBase,sampleDisplacement,chartInput,spatialInput,
    displacedDirection,sampleInclusion]

theorem actual_ray_separation_taylor
    {rho k s slope : ℝ} {W : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1)) ^ ((5 : ℝ)⁻¹))
    (hx : ContinuousAt x (0,k)) (hx₀ : x (0,k) = (k,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0)
    (hW : HasDerivAt W s 0) (hW₀ : W 0 = k) (hSlope : slope ≠ s)
    (hContact : ∀ᶠ t in 𝓝 0, (x (t,W t)).2 = (x (t,W t)).1)
    (base direction ratioFactor : ℝ × ℝ) :
    let Y := rayChartCoordinates k slope W x direction ratioFactor
    let P := raySeparationPolynomial rho k s slope base direction ratioFactor
    (fun z => capRotationSeparation rho (sampleSegment (chartInput k base (Y z),1)) - P.eval z)
      =o[𝓝 0] (fun z => ‖z‖^(2:ℕ)) := by
  intro Y P
  let Q := rayChartPolynomial rho k s slope direction ratioFactor
  let S := (spatialExpression rho k base).2.2.series
  let f := capRotationSeparation rho ∘ spatialInput k base
  let g (z : Fin 2 → ℝ) (i : Fin 7) := (Q i).eval z
  let r (y : Fin 7 → ℝ) := (S.truncTotal 3).eval y
  obtain ⟨hRho,_,_,_,hkPos,_⟩ := moving_stationary_branch hRoot hk
  have hTaylor : HasTruncatedTaylor 2 f S :=
    HasTruncatedTaylor.lower (spatial_source_taylor base hRho hkPos).2.2.2.2.2 (by decide)
  obtain ⟨hY,hQ₀,hApprox⟩ := actual_ray_chart_coordinates_taylor hRoot hk hx hx₀ hStat
    hW hW₀ hSlope hContact direction ratioFactor
  have hYt : Tendsto Y (𝓝 0) (𝓝 0) :=
    hY.trans_tendsto (by simpa using (tendsto_id : Tendsto id (𝓝 0) (𝓝 (0 : Fin 2 → ℝ))))
  have hGt : Tendsto g (𝓝 0) (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    have h : Continuous (g · i) := MvPolynomial.continuous_eval _
    have hZero : g 0 i = 0 := hQ₀ i
    simpa only [hZero,Pi.zero_apply] using (h.continuousAt (x := 0)).tendsto
  have hF : (fun z => f (Y z)-r (Y z)) =o[𝓝 0] (fun z => ‖z‖^(2:ℕ)) :=
    (hTaylor.comp_tendsto hYt).trans_isBigO (hY.norm_norm.pow 2)
  have hR : AnalyticAt ℝ r 0 :=
    AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℝ (Fin 7 → ℝ))
      (S.truncTotal 3) 0 (Set.mem_univ _)
  have hSub : (fun z => r (Y z)-r (g z)) =o[𝓝 0] (fun z => ‖z‖^(2:ℕ)) :=
    (hR.hasStrictFDerivAt.isBigO_sub.comp_tendsto (hYt.prodMk_nhds hGt)).trans_isLittleO hApprox
  refine (hF.add hSub).congr_left fun z => ?_
  have hEval : P.eval z = r (g z) := by
    change (MvPolynomial.bind₁ Q (S.truncTotal 3)).eval z = _
    unfold MvPolynomial.eval
    rw [MvPolynomial.eval₂Hom_bind₁]
    rfl
  rw [hEval,sampleSegment_at_one]
  simp only [f,Function.comp_def]
  ring

def polarDirection (rho θ : ℝ) : ℝ × ℝ :=
  (Real.cos θ/√(5*anchorScaleCoefficient rho 1),Real.sin θ/√(radialCoefficient rho rho 1))

theorem actual_polar_polynomial_remainders
    {rho k s slope : ℝ} {W b : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1)) ^ ((5 : ℝ)⁻¹))
    (hx : ContinuousAt x (0,k)) (hx₀ : x (0,k) = (k,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0)
    (hW : HasDerivAt W s 0) (hW₀ : W 0 = k) (hSlope : slope ≠ s)
    (hContact : ∀ᶠ t in 𝓝 0, (x (t,W t)).2 = (x (t,W t)).1)
    (θ β r₀ : ℝ) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let v := polarDirection rho θ
    let base := r₀ • v
    let A := rayEnergyPolynomial rho k s slope base v 0
    let C := rayMixedPolynomial rho k s slope base v 0
    let G := raySeparationPolynomial rho k s slope base v 0
    let chart (z : ℝ × ℝ) :=
      polarChart (H := H) (D := D) W x ((((z.1,k+slope*z.1),b z.1),(θ,β)),r₀+z.2)
    ((fun z => energyAverage rho (chart z)-A.eval (twoCoordinates z)) =o[𝓝 0] (fun z => ‖z‖^(2:ℕ))) ∧
    ((fun z => mixedAverage rho (chart z)-C.eval (twoCoordinates z)) =o[𝓝 0] (fun z => ‖z‖^(2:ℕ))) ∧
    ((fun z => capRotationSeparation rho (sampleSegment (chart z,1))-G.eval (twoCoordinates z))
      =o[𝓝 0] (fun z => ‖z‖^(2:ℕ))) := by
  intro H D v base A C G chart
  let Y := rayChartCoordinates k slope W x v 0
  have hChart (z : ℝ × ℝ) : chartInput k base (Y (twoCoordinates z)) = chart z := by
    simp [Y,chartInput,chart,polarChart,displacedDirection,rayChartCoordinates,twoCoordinates,
      base,v,polarDirection,Prod.smul_def,smul_eq_mul,H,D,add_mul]
    constructor <;> ring
  obtain ⟨hA,hC⟩ := actual_ray_chart_taylor hRoot hk hx hx₀ hStat hW hW₀ hSlope hContact base v 0
  have hG := actual_ray_separation_taylor hRoot hk hx hx₀ hStat hW hW₀ hSlope hContact base v 0
  refine ⟨?_,?_,?_⟩
  · simpa only [Function.comp_def,twoCoordinates_norm,show rayChartCoordinates k slope W x v 0 = Y from rfl,
      hChart,A,rayEnergyPolynomial] using hA.comp_tendsto twoCoordinates_tendsto
  · simpa only [Function.comp_def,twoCoordinates_norm,show rayChartCoordinates k slope W x v 0 = Y from rfl,
      hChart,C,rayMixedPolynomial] using hC.comp_tendsto twoCoordinates_tendsto
  · simpa only [Function.comp_def,twoCoordinates_norm,show rayChartCoordinates k slope W x v 0 = Y from rfl,
      hChart,G] using hG.comp_tendsto twoCoordinates_tendsto


end
end NymanTaylor
