/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/CancellationSlopeIdentity
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Cancellation Slope Identity for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.PolarNodeInputs
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.QuadraticCutoff

open Real
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap
open JointDirectionReduction
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactBranchJointGeometry
open MovingCapWeakGap.ContactProfile MovingCapWeakGap.ContactBranchDisagreementVolume
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData

namespace NymanTaylor

theorem cancellingSlope_eq_ratio {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    let G := jointSeparation rho (0,k,k)
    let c := 32*k*(√a)^3/(3*G*√H)
    let u := D/(H+D)
    let α := 7*anchorScaleCoefficient rho 1-rho*deriv (fun r => anchorScaleCoefficient r 1) rho
    let γ := 2*leadingGap rho 1-rho*deriv (fun r => leadingGap r 1) rho
    let Δ := k*α-3*γ/(2*k^4)
    cancellingSlope rho k =
      (c*(4*k-3*Δ/(H+D)+2*contactSlope rho k*u^2/k))/(2*c*u^2/k) := by
  intro H D a G c u α γ Δ
  obtain ⟨hρ,hA,_,hD,hkPos,_⟩ := moving_stationary_branch hRoot hk
  have hH : 0 < H := mul_pos (by norm_num) hA
  have hG : 0 < G := by
    obtain ⟨_,_,hSep,_⟩ := moving_joint_profile_extension (w := k) (q := k) hρ hkPos.ne'
    simpa [G,movingCap] using hSep
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hu : 0 < u := by dsimp [u]; positivity
  change contactSlope rho k+(4*k-3*Δ/(H+D))*k/(2*u^2) =
      (c*(4*k-3*Δ/(H+D)+2*contactSlope rho k*u^2/k))/(2*c*u^2/k)
  field_simp [hc.ne',hu.ne',hkPos.ne',(add_pos hH hD).ne']
  ring


end NymanTaylor
