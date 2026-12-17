/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Quadrature/FiniteSum
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Quadrature/FiniteSum
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: The actual second polar variation has an exact finite angular and radial formula. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature.Rules
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature.AngularDerivatives
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature.SliceIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! The actual second polar variation has an exact finite angular and radial formula. -/

set_option autoImplicit false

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

open MvPolynomial
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.PolarMass

private theorem integrate_polar_three_coordinates (f : PolarPoint → ℝ)
    (hf : Integrable f polarUnitMeasure) :
    (∫ z, f z ∂polarUnitMeasure) =
      ∫ θ in Ioo (-π) π, ∫ β in (0:ℝ)..1, ∫ z in (0:ℝ)..1, f (θ,β,z) := by
  let θμ := (volume : Measure ℝ).restrict (Ioo (-π) π)
  let u := (volume : Measure ℝ).restrict (Icc (0:ℝ) 1)
  change Integrable f (θμ.prod (u.prod u)) at hf
  change (∫ z, f z ∂(θμ.prod (u.prod u))) = _
  rw [integral_prod f hf]
  apply integral_congr_ae
  filter_upwards [hf.prod_right_ae] with θ hθ
  rw [integral_prod _ hθ]
  simp only [u,intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc]

private theorem fixed_sign_polar_mass_inner_quadrature_on_ray
    {rho k slope S : ℝ} {W b : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 2 W 0)
    (hx₀ : x (0,k) = (k,k)) (hx : ContDiffAt ℝ 2 x (0,k))
    (hb : ContDiffAt ℝ 2 b 0) :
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
    let Q (θ β : ℝ) := (9/40)*J (θ,β,1/3)+(9/20)*J (θ,β,2/3)+(13/120)*J (θ,β,1)
    iteratedDeriv 2 (fixedSignPolarMassOnRay rho k slope S W x b) 0 =
      ∫ θ in Ioo (-π) π, (if 0 < sin θ then 1 else -1)*(2*Q θ 0+Q θ 1)/3 := by
  classical
  intro H D a hb₀ hS chart c g U F ray q cutoff weight d₁ d₂ J Q
  let sign (θ : ℝ) : ℝ := if 0 < sin θ then 1 else -1
  let I (z : PolarPoint) := sign z.1 * J z
  have hMain := fixed_sign_polar_mass_integrable_second_derivative_on_ray
    (slope := slope) (S := S) hRoot hk hW₀ hW hx₀ hx hb hb₀ hS
  have hEq : iteratedDeriv 2 (fixedSignPolarMassOnRay rho k slope S W x b) 0 =
      ∫ z, I z ∂polarUnitMeasure := hMain.1
  have hI : Integrable I polarUnitMeasure := hMain.2
  rw [hEq,integrate_polar_three_coordinates I hI]
  apply integral_congr_ae
  filter_upwards with θ
  have hAux := actual_polar_second_integrand_auxiliary_powers (slope := slope) hRoot hk
    hW₀ hW hx₀ hx hb θ hb₀
  obtain ⟨a₂,a₃,a₄,b₂,hPoly⟩ := hAux
  have hPoly' (β z : ℝ) : J (θ,β,z) = (a₂+b₂*β^2)*z^2+a₃*z^3+a₄*z^4 := hPoly β z
  have hInt := polar_coefficient_inner_quadrature (fun β z => J (θ,β,z)) a₂ a₃ a₄ b₂ hPoly'
  change (∫ β in (0:ℝ)..1, ∫ z in (0:ℝ)..1, sign θ*J (θ,β,z)) =
    sign θ*(2*Q θ 0+Q θ 1)/3
  simp only [intervalIntegral.integral_const_mul]
  change (∫ β in (0:ℝ)..1, ∫ z in (0:ℝ)..1, J (θ,β,z)) = (2*Q θ 0+Q θ 1)/3 at hInt
  rw [hInt]
  ring


theorem fixed_sign_polar_mass_finite_quadrature_on_ray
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
    let Q (θ β : ℝ) := (9/40)*J (θ,β,1/3)+(9/20)*J (θ,β,2/3)+(13/120)*J (θ,β,1)
    let L (θ : ℝ) := (2*Q θ 0+Q θ 1)/3
    let R (x : ℝ) := (L (arccos x)-L (-arccos x))/√(1-x^2)
    let cₛ := √smallNodeSquared
    let cₗ := √largeNodeSquared
    readDerivative (fixedSignPolarMassOnRay rho k slope S W x b) =
      smallWeight*(R (-cₛ)+R cₛ)+largeWeight*(R (-cₗ)+R cₗ) := by
  intro readDerivative H D a hb₀ hS chart c g U F ray q cutoff weight d₁ d₂ J Q L R cₛ cₗ
  have degJ (β z : ℝ) : AngularDegree.AtMost 7 (fun θ => J (θ,β,z)) := by
    have hF := actual_polar_cutoff_angular_degrees (slope := slope)
      hRoot hk hW₀ hW hx₀ hx hb β (√a) hb₀
    have hA := actual_polar_amplitude_angular_degrees (slope := slope)
      hRoot hk hW₀ hW hx₀ hx hb β z (√a) hb₀
    have ht : AngularDegree.AtMost 3 (fun θ => deriv (fun t => cutoff (θ,β,z) (t,√a)) 0) := hF.1
    have htr : AngularDegree.AtMost 3 (fun θ =>
        deriv (fun s => deriv (fun t => cutoff (θ,β,z) (t,s)) 0) (√a)) := hF.2.1
    have htt : AngularDegree.AtMost 4 (fun θ =>
        iteratedDeriv 2 (fun t => cutoff (θ,β,z) (t,√a)) 0) := hF.2.2
    have ha₁ : AngularDegree.AtMost 3 (fun θ => d₁ (θ,β,z)) :=
      AngularDegree.over_const (AngularDegree.neg ht) (2*√a)
    have ha₁₂ : AngularDegree.AtMost 6 (fun θ => (d₁ (θ,β,z))^2) :=
      AngularDegree.square ha₁
    have ha₂ : AngularDegree.AtMost 6 (fun θ => d₂ (θ,β,z)) := by
      exact AngularDegree.over_const (AngularDegree.neg (AngularDegree.add
        (AngularDegree.add (AngularDegree.weaken htt (by decide))
          (AngularDegree.mul (AngularDegree.scale ha₁ 2) htr))
        (AngularDegree.scale ha₁₂ 2))) (2*√a)
    have hA_tt : AngularDegree.AtMost 3 (fun θ =>
        iteratedDeriv 2 (fun t => weight (θ,β,z) (t,√a)) 0) := hA.1
    have hA_tr : AngularDegree.AtMost 2 (fun θ =>
        deriv (fun s => deriv (fun t => weight (θ,β,z) (t,s)) 0) (√a)) := hA.2.1
    have hA_r : AngularDegree.AtMost 1 (fun θ =>
        deriv (fun s => weight (θ,β,z) (0,s)) (√a)) := hA.2.2.1
    have hA_rr : AngularDegree.AtMost 1 (fun θ =>
        iteratedDeriv 2 (fun s => weight (θ,β,z) (0,s)) (√a)) := hA.2.2.2
    exact AngularDegree.add (AngularDegree.add (AngularDegree.add
      (AngularDegree.weaken hA_tt (by decide))
      (AngularDegree.weaken (AngularDegree.mul (AngularDegree.scale ha₁ 2) hA_tr) (by decide)))
      (AngularDegree.mul ha₁₂ hA_rr)) (AngularDegree.mul ha₂ hA_r)
  have hQ (β : ℝ) : AngularDegree.AtMost 7 (fun θ => Q θ β) :=
    AngularDegree.add (AngularDegree.add
      (AngularDegree.scale (degJ β (1/3)) (9/40)) (AngularDegree.scale (degJ β (2/3)) (9/20)))
      (AngularDegree.scale (degJ β 1) (13/120))
  have hL : AngularDegree.AtMost 7 L :=
    AngularDegree.over_const (AngularDegree.add (AngularDegree.scale (hQ 0) 2) (hQ 1)) 3
  obtain ⟨P,hP,hEval⟩ := hL
  have hInt : iteratedDeriv 2 (fixedSignPolarMassOnRay rho k slope S W x b) 0 =
      ∫ θ in Ioo (-π) π, (if 0 < sin θ then 1 else -1)*L θ := by
    rw [fixed_sign_polar_mass_inner_quadrature_on_ray (slope := slope) (S := S)
      hRoot hk hW₀ hW hx₀ hx hb hb₀ hS]
    apply integral_congr_ae
    filter_upwards with θ
    dsimp only [L]
    ring
  change iteratedDeriv 2 (fixedSignPolarMassOnRay rho k slope S W x b) 0 = _
  rw [hInt]
  simp_rw [hEval]
  rw [quadrature_contact_angular_sign P hP]
  have hReflect (x : ℝ) (hx : |x| < 1) : (reflectedAngularPolynomial P).eval x = R x := by
    rw [reflected_angular_polynomial_eval P hx]
    obtain ⟨hlo,hhi⟩ := abs_lt.mp hx
    dsimp only [R]
    rw [hEval,hEval,cos_neg,sin_neg,cos_arccos hlo.le hhi.le,sin_arccos]
  have hsmall : |cₛ| < 1 := by
    have hx : smallNodeSquared < 1 := by
      have h := Real.sqrt_nonneg (6/5:ℝ)
      dsimp [smallNodeSquared]
      linarith
    rw [abs_of_nonneg (sqrt_nonneg _)]
    exact (Real.sqrt_lt' (by norm_num)).2 (by simpa using hx)
  have hlarge : |cₗ| < 1 := by
    have hx : largeNodeSquared < 1 := by
      have h : √(6/5:ℝ) < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
      dsimp [largeNodeSquared]
      linarith
    rw [abs_of_nonneg (sqrt_nonneg _)]
    exact (Real.sqrt_lt' (by norm_num)).2 (by simpa using hx)
  change smallWeight*((reflectedAngularPolynomial P).eval (-cₛ)+(reflectedAngularPolynomial P).eval cₛ)+
    largeWeight*((reflectedAngularPolynomial P).eval (-cₗ)+(reflectedAngularPolynomial P).eval cₗ) = _
  rw [hReflect (-cₛ) (by simpa using hsmall),hReflect cₛ hsmall,
    hReflect (-cₗ) (by simpa using hlarge),hReflect cₗ hlarge]

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature
