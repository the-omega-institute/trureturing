/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/CertificateParameters
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/CancellationRayCertified.cancellation_ray_certified; instance=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/PolarVerifiedInterval.cancelling_coefficient_interval
   digest: Certificate Parameters for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.IntervalSteps
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCurve
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial

open Set
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial

theorem radial_root_in_tight_interval {rho : ℝ} (hRoot : anchorRadialNumerator rho = 0) :
    rho ∈ Icc (0.82224942295633599170265 : ℝ) 0.82224942295633599170275 := by
  obtain ⟨r0, _, _, hUnique, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  let lo : ℝ := 0.82224942295633599170265
  let hi : ℝ := 0.82224942295633599170275
  have hSpan : lo ≤ hi := by norm_num [lo,hi]
  have hLo : 0 ≤ anchorRadialNumerator lo := by norm_num [anchorRadialNumerator,lo]
  have hHi : anchorRadialNumerator hi ≤ 0 := by norm_num [anchorRadialNumerator,hi]
  have hCont : Continuous anchorRadialNumerator := by unfold anchorRadialNumerator; fun_prop
  obtain ⟨r,hr,hr₀⟩ := intermediate_value_Icc' hSpan hCont.continuousOn ⟨hHi,hLo⟩
  exact (hUnique rho hRoot).symm ▸ (hUnique r hr₀ ▸ hr)


open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCurve

theorem balanced_depth_in_tight_interval {rho k : ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)) :
    k ∈ Icc (0.50583201703689598531 : ℝ) 0.50583201703689598533 := by
  obtain ⟨_,hA,_,_,hkPos,hBalance,_⟩ := moving_stationary_branch hRoot hk
  have hr := radial_root_in_tight_interval hRoot
  have hRatio : k^5 = 3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1) :=
    (eq_div_iff (mul_pos (by norm_num) hA).ne').2 (by linarith [hBalance])
  have hr1 : 0 < 1-rho := by linarith [hr.2]
  have hr2 : 0 < 2-rho := by linarith [hr.2]
  have hN : 0 < 30*rho^2-33*rho+36 := by nlinarith [sq_nonneg (rho-(11/20 : ℝ))]
  have hFormula : k^5 = (3*(rho^2-2*rho+4))/(8*(2-rho)*(30*rho^2-33*rho+36)) := by
    rw [hRatio]
    norm_num [leadingGap,anchorScaleCoefficient]
    field_simp [hr1.ne',hr2.ne',hN.ne']
    ring
  have hDen : 0 < 8*(2-rho)*(30*rho^2-33*rho+36) := by positivity
  have hlow : (0.50583201703689598531 : ℝ)^5 ≤ k^5 := by
    rw [hFormula,le_div_iff₀ hDen]
    dyadic_interval [prec := 128]
  have hhigh : k^5 ≤ (0.50583201703689598533 : ℝ)^5 := by
    rw [hFormula,div_le_iff₀ hDen]
    dyadic_interval [prec := 128]
  exact ⟨(pow_le_pow_iff_left₀ (by norm_num) hkPos.le (by norm_num)).mp hlow,
    (pow_le_pow_iff_left₀ hkPos.le (by norm_num) (by norm_num)).mp hhigh⟩
