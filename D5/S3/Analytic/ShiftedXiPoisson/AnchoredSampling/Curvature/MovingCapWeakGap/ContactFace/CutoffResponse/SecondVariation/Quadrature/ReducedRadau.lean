/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Quadrature/ReducedRadau
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Weighted Radau and one-node integration for the second polar variation. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature.FiniteSum

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open JointDirectionReduction
open FixedCapWeakGap FixedCapAnchorRadial SignedDirectionGain WeightedCappedLimit QuarticDepthInfima
open MovingCapWeakGap.ContactProfile MovingCapWeakGap.ContactBranchDisagreementVolume
open MovingCapWeakGap.ContactBranchJointGeometry MovingCapWeakGap.ContactBranchActiveRateGeometry
open MovingCapWeakGap.ContactBranchVariableGeometry
open MovingCapWeakGap.ContactFace.UpperFaceMinimum MovingCapWeakGap.ContactCurve
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ChartMass
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.PolarMass
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.RadialSublevel
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.PolarFactors
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.ProfileRegularity

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.PolarMass

private theorem reduced_polar_inner_rule {f : ℝ → ℝ → ℝ}
    {a₂ a₃ a₄ b₂ : ℝ}
    (hShape : ∀ β z, f β z = (a₂+b₂*β^2)*z^2+a₃*z^3+a₄*z^4) :
    let Q (β : ℝ) := (9/40)*f β (1/3)+(9/20)*f β (2/3)+(13/120)*f β 1
    (2*Q 0+Q 1)/3 = (125/216)*f (√(1/3)) (3/5)+(1/8)*f (√(1/3)) 1 := by
  dsimp only
  simp_rw [hShape]
  rw [Real.sq_sqrt (by norm_num : 0 ≤ (1/3 : ℝ))]
  ring

theorem fixed_sign_polar_mass_reduced_quadrature_on_ray
    {rho k slope S : ℝ} {W b : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 2 W 0)
    (hx₀ : x (0,k) = (k,k)) (hx : ContDiffAt ℝ 2 x (0,k))
    (hb : ContDiffAt ℝ 2 b 0) :
    let readDerivative (mass : ℝ → ℝ) := iteratedDeriv 2 mass 0
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    b 0 = a → √a < S →
    let chart := polarChart (H := H) (D := D) W x
    let c := mixedAverage rho ∘ chart
    let g := capRotationSeparation rho ∘ fun u => sampleSegment (chart u,1)
    let U (u : PolarArguments) := √((g u)^2+4*(u.1.1.1.1)^4*(chart u).2.1^2*(c u)^2)
    let F (u : PolarArguments) := energyAverage rho (chart u) -
      (u.1.1.1.1)^2*(2*(c u)^2/(U u+g u))*(1-u.1.2.2^2)-u.1.1.2
    let ray (t : ℝ) : LevelParameter := ((t,k+slope*t),b t)
    let q (z : PolarPoint) (v : ℝ × ℝ) : PolarArguments := ((ray v.1,z.1,z.2.1),v.2)
    let cutoff (z : PolarPoint) (v : ℝ × ℝ) := F (q z v)
    let weight (z : PolarPoint) (v : ℝ × ℝ) :=
      4*v.2^2*z.2.2*c (q z (v.1,v.2*z.2.2))/(√H*√D*U (q z (v.1,v.2*z.2.2)))
    let d₁ (z : PolarPoint) := -(deriv (fun t => cutoff z (t,√a)) 0)/(2*√a)
    let d₂ (z : PolarPoint) := -(
      iteratedDeriv 2 (fun t => cutoff z (t,√a)) 0 +
      2*d₁ z*deriv (fun s => deriv (fun t => cutoff z (t,s)) 0) (√a) +
      2*(d₁ z)^2)/(2*√a)
    let J (z : PolarPoint) :=
      iteratedDeriv 2 (fun t => weight z (t,√a)) 0 +
      2*d₁ z*deriv (fun s => deriv (fun t => weight z (t,s)) 0) (√a) +
      (d₁ z)^2*iteratedDeriv 2 (fun s => weight z (0,s)) (√a) +
      d₂ z*deriv (fun s => weight z (0,s)) (√a)
    let L (θ : ℝ) := (125/216)*J (θ,√(1/3),3/5)+(1/8)*J (θ,√(1/3),1)
    let R (x : ℝ) := (L (arccos x)-L (-arccos x))/√(1-x^2)
    let cₛ := √smallNodeSquared
    let cₗ := √largeNodeSquared
    readDerivative (fixedSignPolarMassOnRay rho k slope S W x b) =
      smallWeight*(R (-cₛ)+R cₛ)+largeWeight*(R (-cₗ)+R cₗ) := by
  intro readDerivative H D a hb₀ hS chart c g U F ray q cutoff weight d₁ d₂ J L R cₛ cₗ
  let Q (θ β : ℝ) := (9/40)*J (θ,β,1/3)+(9/20)*J (θ,β,2/3)+(13/120)*J (θ,β,1)
  let L₀ (θ : ℝ) := (2*Q θ 0+Q θ 1)/3
  let R₀ (x : ℝ) := (L₀ (arccos x)-L₀ (-arccos x))/√(1-x^2)
  have hEquality : L₀ = L := by
    funext θ
    obtain ⟨a₂,a₃,a₄,b₂,hPoly⟩ := actual_polar_second_integrand_auxiliary_powers
      (slope := slope) hRoot hk hW₀ hW hx₀ hx hb θ hb₀
    have hPoly' (β z : ℝ) : J (θ,β,z) = (a₂+b₂*β^2)*z^2+a₃*z^3+a₄*z^4 := hPoly β z
    exact reduced_polar_inner_rule hPoly'
  have hReflect : R₀ = R := by
    unfold R₀ R
    rw [hEquality]
  have hFormula := fixed_sign_polar_mass_finite_quadrature_on_ray
    (slope := slope) (S := S) hRoot hk hW₀ hW hx₀ hx hb hb₀ hS
  change readDerivative (fixedSignPolarMassOnRay rho k slope S W x b) =
    smallWeight*(R₀ (-cₛ)+R₀ cₛ)+largeWeight*(R₀ (-cₗ)+R₀ cₗ) at hFormula
  rwa [hReflect] at hFormula

end
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature
