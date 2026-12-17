/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/ActualStationaryJetBounds
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Actual Stationary Jet Bounds for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.StationaryJetBounds

open MvPowerSeries

namespace NymanTaylor

theorem stationarySeries_constantCoeff_zero
    (p : Fin 2 → MvPowerSeries (Fin 4) ℝ) (c : Fin 2 → ℝ) (j : ℕ) (i : Fin 2) :
    (_root_.stationarySeries p c j i).constantCoeff = 0 := by
  induction j with
  | zero => simp [_root_.stationarySeries]
  | succ j ih =>
    rw [_root_.stationarySeries, stationaryCorrection, map_sub, ih, smul_eq_C_mul, map_mul]
    have h : ((stationaryResidual p (_root_.stationarySeries p c j) i).homogeneousComponent
        (j+1)).constantCoeff = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_homogeneousComponent]
      simp
    simp [h]

end NymanTaylor
