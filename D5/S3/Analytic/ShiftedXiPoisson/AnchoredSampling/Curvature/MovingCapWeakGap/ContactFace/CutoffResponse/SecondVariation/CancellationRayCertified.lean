/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/CancellationRayCertified
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/CancellationRayCertified
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: The actual quadratic cutoff coefficient on the cancelling ray lies between 95 and 96. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.PolarVerifiedInterval
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.CancellationBoundsBridge
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.QuadraticCutoff
open Filter Set Real MeasureTheory
open scoped Topology ContDiff symmDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapAnchorRadial FixedCapWeakGap QuarticDepthInfima WeightedCappedLimit JointDirectionReduction
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactBranchDisagreementVolume MovingCapWeakGap.ContactSublevelVolume
open MovingCapWeakGap.ContactSignedDensity


namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.CancellationRayCertified

noncomputable section

theorem cancellation_ray_certified {rho : ℝ}
    (hr : anchorRadialNumerator rho = 0) :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (cap, weight, depth, direction) := input
      lineHessian (normalizeCost 1 0 weight cap) depth direction
    let A := anchorScaleCoefficient rho 1
    let g := leadingGap rho 1
    let k := (3*g/(2*A))^((5 : ℝ)⁻¹)
    let D := radialCoefficient rho rho 1
    let H := 5*A
    let a := H*D/(H+D)
    let G := jointSeparation rho (0,k,k)
    let C := 32*k*(√a)^3/(3*G*√H)
    let u := D/(H+D)
    let α := 7*A-rho*deriv (fun r => anchorScaleCoefficient r 1) rho
    let γ := 2*g-rho*deriv (fun r => leadingGap r 1) rho
    let s := (k^2*α+γ/k^3)/(2*D)-k^2
    let At := C*(4*k-3*(k*α-3*γ/(2*k^4))/(H+D)+2*s*u^2/k)
    let Aw := -2*C*u^2/k
    let criticalSlope := At/(-Aw)
    ∃ (W b : ℝ → ℝ) (R b₀ : ℝ), W 0 = k ∧ HasDerivAt W s 0 ∧ 0 < R ∧ criticalSlope > s ∧
      b₀ = NymanTaylor.reducedQuadraticCoefficient rho k s criticalSlope ∧
      (95:ℝ) < b₀ ∧ b₀ < 96 ∧
      ∀ L ε : ℝ, 0 < L → 0 < ε → ∀ᶠ t in 𝓝[>] (0:ℝ),
        let w := k+criticalSlope*t
        let e (y : (ℝ × ℝ) × (ℝ × ℝ)) := readH (capAt rho (t,w),t^5,y.1,y.2)
        let Q := sInf (e '' cappedUnitDirections)
        let d := w-W t
        0 < d ∧ (∃ y ∈ cappedUnitDirections, e y = Q ∧
          ∀ z ∈ cappedUnitDirections, e z = Q → z.1 = y.1) ∧
        ∀ y ∈ cappedUnitDirections, e y = Q →
          let E (m : ℝ) := normalizedReferenceExcess rho w (t,scaledDepth t y.1,(m,m))
          ∃ m ∈ Icc (k-R) (k+R), IsMinOn E (Icc (k-R) (k+R)) m ∧
            ∀ m' ∈ Icc (k-R) (k+R), IsMinOn E (Icc (k-R) (k+R)) m' →
              E m'/d^2 = b t ∧
              ∀ ell ∈ Icc (-L) L,
              let S := contactSamples e y.2 (Q+t^2*E m'+t^4*d^2*ell)
              let V := volume.real (branchGate t (fun β => arcsin (t*β)) S ∆
                branchGate t (fun β => π-arcsin (t*β)) S)
              |(V/(t*d^3)-C)/t^2-b₀-16*k*√a/(G*√H)*ell| ≤ ε := by
  exact cancellation_ray_bounds_of_series_comparison hr
    (NymanTaylor.NodeCertificate.cancelling_coefficient_strict hr rfl)

end
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.CancellationRayCertified
