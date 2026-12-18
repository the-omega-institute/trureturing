/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/CertifiedStationaryTables
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/CancellationRayCertified.cancellation_ray_certified; instance=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/PolarVerifiedInterval.cancelling_coefficient_interval
   digest: Certified Stationary Tables for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.ProfileDepthReplay
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.StationaryTableChallenge

open MvPowerSeries NymanTaylor.StationaryReplay
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap
open NymanTaylor.ProfileInputChallenge
namespace NymanTaylor.ProfileReplay

theorem certifiedStationaryDepth {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hDepth : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)) :
    DepthEnclosure ![stage3Axis0,stage3Axis1] rho k := by
  let G (i : Fin 2) := intervals491.pderiv (if i = 0 then 2 else 3)
  let p := stationaryGradientSeries rho k
  let c := stationaryCurvature rho
  have hG (i : Fin 2) : (G i).Encloses (p i) 4 :=
    JetBounds.pderiv_sound (profileCertifiedFromRoot hRoot hDepth) (if i = 0 then 2 else 3)
  have hC := curvatureCertifiedFromRoot hRoot hDepth
  have hnz : ∀ i, (curvatureIntervals i).avoidsZero = true := by
    intro i
    fin_cases i <;> decide +kernel
  have h0 : ∀ i : Fin 2, (![stage0Axis0,stage0Axis1] i).Encloses (stationarySeries p c 0 i) 4 := by
    intro i
    fin_cases i <;> intro m _ <;>
      change (lookupCoefficient [] m).Holds 0 <;>
      rw [show lookupCoefficient [] m = constantBounds 0 from rfl] <;>
      simpa only [Rat.cast_zero] using (constantBounds_sound 0)
  have h1 := stationaryStep_certifies (result := ![stage1Axis0,stage1Axis1]) hG hC hnz h0
    (by intro i; fin_cases i; exact stageCheck1Axis0; exact stageCheck1Axis1)
  have h2 := stationaryStep_certifies (result := ![stage2Axis0,stage2Axis1]) hG hC hnz h1
    (by intro i; fin_cases i; exact stageCheck2Axis0; exact stageCheck2Axis1)
  exact stationaryStep_certifies hG hC hnz h2
    (by intro i; fin_cases i; exact stageCheck3Axis0; exact stageCheck3Axis1)


end NymanTaylor.ProfileReplay
