/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/StationaryStepReplay
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/CancellationRayCertified.cancellation_ray_certified; instance=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/PolarVerifiedInterval.cancelling_coefficient_interval
   digest: Stationary Step Replay for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.RayDepthScalarBounds
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.JetTableCheck
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.StationaryReplayTables

open Finsupp MvPowerSeries
open NymanTaylor (stationarySeries_constantCoeff_zero)

namespace NymanTaylor

def stationaryStep {d : ℕ} (gradient : JetBounds (Fin 4))
    (curvature : Bounds) (prev : Fin 2 → JetBounds (Fin 2)) (i : Fin 2) (n : ℕ) :
    JetBounds (Fin 2) :=
  let chart := ![JetBounds.coordinate 0, JetBounds.coordinate 1, prev 0, prev 1]
  let residual := JetBounds.substitute [0,1,2,3] gradient chart d
  (prev i).sub ((residual.homogeneous (n+1)).scale curvature.inv)

theorem stationaryStep_certifies {G : Fin 2 → JetBounds (Fin 4)} {C : Fin 2 → Bounds}
    {previous result : Fin 2 → JetBounds (Fin 2)}
    {p : Fin 2 → MvPowerSeries (Fin 4) ℝ} {c : Fin 2 → ℝ} {j : ℕ}
    (hp : ∀ i, (G i).Encloses (p i) 4)
    (hC : ∀ i, (C i).Holds (c i))
    (hNonzero : ∀ i, (C i).avoidsZero = true)
    (hOld : ∀ i, (previous i).Encloses (stationarySeries p c j i) 4)
    (hCheck : ∀ i, jetTableRefines 4 (stationaryStep (d := 4) (G i) (C i) previous i j) (result i) = true)
    (i : Fin 2) :
    (result i).Encloses (stationarySeries p c (j+1) i) 4 := by
  let chart := ![JetBounds.coordinate 0, JetBounds.coordinate 1, previous 0, previous 1]
  let s := stationarySeries p c j
  have hPacked : ∀ k : Fin 4, (chart k).Encloses (packStationarySeries s k) 4 := by
    intro k
    fin_cases k
    · exact JetBounds.coordinate_sound 0 4
    · exact JetBounds.coordinate_sound 1 4
    · exact hOld 0
    · exact hOld 1
  have hConst : ∀ k : Fin 4, (packStationarySeries s k).constantCoeff = 0 := by
    intro k
    fin_cases k <;> simp [packStationarySeries, s, stationarySeries_constantCoeff_zero]
  have hResidual := JetBounds.substitute_sound (coordinates := [0,1,2,3])
    (by decide) (by decide) (hp i) hPacked hConst
  have hStep := JetBounds.sub_sound (hOld i) (JetBounds.scale_sound
    (Bounds.inv_sound (hC i) (hNonzero i)) (JetBounds.homogeneous_sound hResidual (j+1)))
  have h := jetTableRefines_sound hStep (hCheck i)
  simpa only [stationarySeries, stationaryCorrection, stationaryResidual, smul_eq_C_mul, s] using h


end NymanTaylor
