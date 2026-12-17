/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Taylor/Coefficient
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: The polar mass coefficient is the reduced finite sum of formal Taylor coefficients. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Taylor.NodeTaylor
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature.ReducedRadau

open Filter Asymptotics Real
open scoped Topology ContDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapAnchorRadial FixedCapWeakGap
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactBranchDisagreementVolume MovingCapWeakGap.ContactBranchVariableGeometry
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ChartMass
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.PolarMass
open MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.PolarMass
open MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature

namespace NymanTaylor
noncomputable section

def nodeQuadraticCoefficient (rho k s slope θ β w : ℝ) : ℝ :=
  let r := √(contactLevel rho)
  let F := (nodeCutoffSeries rho k s slope θ β r).truncTotal 3
  let A := (nodeWeightSeries rho k s slope θ w r).truncTotal 3
  let f (i j : ℕ) := F.coeff (exponent i j)
  let a (i j : ℕ) := A.coeff (exponent i j)
  let b₁ := -f 1 0/(2*r)
  let b₂ := -(f 2 0+f 1 1*b₁+b₁^2)/(2*r)
  a 2 0+a 1 1*b₁+a 0 2*b₁^2+a 0 1*b₂

def reducedQuadraticCoefficient (rho k s slope : ℝ) : ℝ :=
  let β := √(1/3 : ℝ)
  let L (θ : ℝ) := (125/216)*nodeQuadraticCoefficient rho k s slope θ β (3/5)+
    (1/8)*nodeQuadraticCoefficient rho k s slope θ β 1
  let R (c : ℝ) := (L (arccos c)-L (-arccos c))/√(1-c^2)
  let cₛ := √smallNodeSquared
  let cₗ := √largeNodeSquared
  smallWeight*(R (-cₛ)+R cₛ)+largeWeight*(R (-cₗ)+R cₗ)

theorem polar_quadratic_mass_matches_series
    {rho k s slope S : ℝ} {W b : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1)) ^ ((5 : ℝ)⁻¹))
    (hx : ContDiffAt ℝ 2 x (0,k)) (hx₀ : x (0,k) = (k,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0)
    (hW : ContDiffAt ℝ 2 W 0) (hW' : HasDerivAt W s 0) (hW₀ : W 0 = k) (hSlope : slope ≠ s)
    (hContact : ∀ᶠ t in 𝓝 0, (x (t,W t)).2 = (x (t,W t)).1)
    (hb : ContDiffAt ℝ 2 b 0) (hb₀ : b 0 = contactLevel rho)
    (hbTaylor : (fun t => b t-(contactLevel rho+faceCoefficient rho k s slope 1 0*t+
      faceValueQuadratic rho k s slope*t^2)) =o[𝓝 0] (fun t => t^2))
    (hS : √(contactLevel rho) < S) :
    iteratedDeriv 2 (fixedSignPolarMassOnRay rho k slope S W x b) 0/2 =
      reducedQuadraticCoefficient rho k s slope := by
  let H := 5*anchorScaleCoefficient rho 1
  let D := radialCoefficient rho rho 1
  let r := √(contactLevel rho)
  let chart := polarChart (H := H) (D := D) W x
  let c := mixedAverage rho ∘ chart
  let g := capRotationSeparation rho ∘ fun u => sampleSegment (chart u,1)
  let U (u : PolarArguments) := √((g u)^2+4*(u.1.1.1.1)^4*(chart u).2.1^2*(c u)^2)
  let ray (t : ℝ) : LevelParameter := ((t,k+slope*t),b t)
  let q (z : PolarPoint) (v : ℝ × ℝ) : PolarArguments := ((ray v.1,z.1,z.2.1),v.2)
  let F (z : PolarPoint) (p : ℝ × ℝ) :=
    energyAverage rho (chart (q z p)) -
      p.1^2*(2*(c (q z p))^2/(U (q z p)+g (q z p)))*(1-z.2.1^2)-b p.1
  let A (z : PolarPoint) (v : ℝ × ℝ) :=
    4*v.2^2*z.2.2*c (q z (v.1,v.2*z.2.2))/(√H*√D*U (q z (v.1,v.2*z.2.2)))
  let d₁ (z : PolarPoint) := -(deriv (fun t => F z (t,r)) 0)/(2*r)
  let d₂ (z : PolarPoint) := -(
    iteratedDeriv 2 (fun t => F z (t,r)) 0 +
    2*d₁ z*deriv (fun s => deriv (fun t => F z (t,s)) 0) r +
    2*(d₁ z)^2)/(2*r)
  let J (z : PolarPoint) :=
    iteratedDeriv 2 (fun t => A z (t,r)) 0 +
    2*d₁ z*deriv (fun s => deriv (fun t => A z (t,s)) 0) r +
    (d₁ z)^2*iteratedDeriv 2 (fun s => A z (0,s)) r +
    d₂ z*deriv (fun s => A z (0,s)) r
  let LL (θ : ℝ) := (125/216)*J (θ,√(1/3),3/5)+(1/8)*J (θ,√(1/3),1)
  let RR (x : ℝ) := (LL (arccos x)-LL (-arccos x))/√(1-x^2)
  have hJ (z : PolarPoint) : J z = 2*nodeQuadraticCoefficient rho k s slope z.1 z.2.1 z.2.2 := by
    obtain ⟨hf,ha,hfP,haP⟩ := polar_node_series_match_source hRoot hk hx hx₀ hStat hW hW' hW₀
      hSlope hContact hb hb₀ hbTaylor z.1 z.2.1 z.2.2 r
    have h := (polar_quadratic_readout hf ha
      (polynomial_remainder_to_quadratic hfP) (polynomial_remainder_to_quadratic haP)).2.2
    change J z/2 = nodeQuadraticCoefficient rho k s slope z.1 z.2.1 z.2.2 at h
    linarith only [h]
  have hMass := fixed_sign_polar_mass_reduced_quadrature_on_ray (slope := slope) (S := S)
    hRoot hk hW₀ hW hx₀ hx hb hb₀ hS
  change iteratedDeriv 2 (fixedSignPolarMassOnRay rho k slope S W x b) 0 =
    smallWeight*(RR (-√smallNodeSquared)+RR (√smallNodeSquared))+
      largeWeight*(RR (-√largeNodeSquared)+RR (√largeNodeSquared)) at hMass
  rw [hMass]
  simp only [RR,LL,hJ,reducedQuadraticCoefficient]
  ring


end
end NymanTaylor
