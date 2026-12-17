/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/ProfileDepthReplay
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/CancellationRayCertified.cancellation_ray_certified; instance=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/PolarVerifiedInterval.cancelling_coefficient_interval
   digest: Profile Depth Replay for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.StationaryCoefficients.Replay
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.CertifiedBranchInputs
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.ActualStationaryJetBounds

open Set Real
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap

namespace NymanTaylor.ProfileReplay

def curvatureIntervals : Fin 2 → Bounds :=
  ![⟨2 * 819.92961524511549, 2 * 819.92961524511550⟩,
    ⟨2 * 244.11152392380615, 2 * 244.11152392380616⟩]

theorem profileCertifiedFromRoot {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hDepth : k = (3 * leadingGap rho 1 / (2 * anchorScaleCoefficient rho 1)) ^ ((5 : ℝ)⁻¹)) :
    intervals491.Encloses (profileExpression rho k).series 5 := by
  have hr := radial_root_in_tight_interval hRoot
  have hk := balanced_depth_in_tight_interval hRoot hDepth
  have hRootInterval : rhoInput.Holds rho :=
    ⟨(by norm_num [rhoInput] : (rhoInput.lo : ℝ) ≤ 0.82224942295633599170265).trans hr.1,
      hr.2.trans (by norm_num [rhoInput])⟩
  have hDepthInterval : kInput.Holds k :=
    ⟨(by norm_num [kInput] : (kInput.lo : ℝ) ≤ 0.50583201703689598531).trans hk.1,
      hk.2.trans (by norm_num [kInput])⟩
  have hE : eInput.Holds (√(2:ℝ)/2) := by
    rw [show √(2:ℝ)/2 = √(1/2:ℝ) by
      rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1)]
      have hh := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
      rw [Real.sqrt_one, div_eq_div_iff (by norm_num) (Real.sqrt_pos.2 (by norm_num)).ne']
      nlinarith only [hh]]
    have hHalf : (constantBounds (1/2)).Holds (1/2 : ℝ) := by norm_num [constantBounds, Bounds.Holds]
    exact Bounds.sqrt_sound hHalf (by decide +kernel)
  exact profileCertified rho k hRootInterval hDepthInterval hE

theorem curvatureCertifiedFromRoot {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hDepth : k = (3 * leadingGap rho 1 / (2 * anchorScaleCoefficient rho 1)) ^ ((5 : ℝ)⁻¹)) :
    ∀ i, (curvatureIntervals i).Holds (stationaryCurvature rho i) := by
  obtain ⟨hH,hD,_,_⟩ := cancellation_inputs_enclosed hRoot hDepth
  intro i
  fin_cases i
  · rw [stationaryCurvature]
    norm_num [curvatureIntervals, Bounds.Holds]
    constructor <;> linarith [hH.1,hH.2]
  · norm_num [stationaryCurvature, curvatureIntervals, Bounds.Holds]
    constructor <;> linarith [hD.1,hD.2]

def depthIntervals : Fin 2 → JetBounds (Fin 2) :=
  actualStationaryJetBounds intervals491 curvatureIntervals 112

theorem depthCertifiedFromRoot {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hDepth : k = (3 * leadingGap rho 1 / (2 * anchorScaleCoefficient rho 1)) ^ ((5 : ℝ)⁻¹)) :
    ∀ i : Fin 2, (depthIntervals i).Encloses
      (_root_.stationarySeries (stationaryGradientSeries rho k) (stationaryCurvature rho) 3 i) 4 := by
  exact actualStationaryJetBounds_sound (profileCertifiedFromRoot hRoot hDepth)
    (curvatureCertifiedFromRoot hRoot hDepth) (by intro i; fin_cases i <;> decide +kernel)


end NymanTaylor.ProfileReplay
