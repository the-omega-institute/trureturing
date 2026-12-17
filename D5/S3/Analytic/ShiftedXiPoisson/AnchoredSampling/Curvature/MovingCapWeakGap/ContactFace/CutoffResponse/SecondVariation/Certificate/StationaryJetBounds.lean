/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/StationaryJetBounds
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Stationary Jet Bounds for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.JetSubstitution
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Taylor.StationarySeries

open MvPowerSeries

namespace NymanTaylor

private def chartCoordinates : List (Fin 4) := [0, 1, 2, 3]

def JetBounds.stationarySeries (gradient : Fin 2 → JetBounds (Fin 4)) (diag : Fin 2 → Bounds)
    (order bits : ℕ) : ℕ → Fin 2 → JetBounds (Fin 2)
  | 0 => fun _ => .constant (constantBounds 0)
  | j+1 => fun i =>
    let prev := JetBounds.stationarySeries gradient diag order bits j
    let chart := ![JetBounds.coordinate 0, JetBounds.coordinate 1, prev 0, prev 1]
    let residual := JetBounds.substitute chartCoordinates (gradient i) chart order
    ((prev i).sub ((residual.homogeneous (j+1)).scale (diag i).inv)).dyadic bits

theorem JetBounds.stationarySeries_sound
    {gradient : Fin 2 → JetBounds (Fin 4)} {p : Fin 2 → MvPowerSeries (Fin 4) ℝ}
    {diag : Fin 2 → Bounds} {c : Fin 2 → ℝ} {order bits : ℕ}
    (hp : ∀ i, (gradient i).Encloses (p i) order)
    (hc : ∀ i, (diag i).Holds (c i)) (hnz : ∀ i, (diag i).avoidsZero = true)
    (hs : ∀ j i, (_root_.stationarySeries p c j i).constantCoeff = 0)
    (j : ℕ) (i : Fin 2) :
    (JetBounds.stationarySeries gradient diag order bits j i).Encloses
      (_root_.stationarySeries p c j i) order := by
  induction j generalizing i with
  | zero =>
    simpa [JetBounds.stationarySeries, _root_.stationarySeries] using
      JetBounds.constant_sound (ι := Fin 2) (constantBounds_sound 0) order
  | succ j ih =>
    let prev := JetBounds.stationarySeries gradient diag order bits j
    let s := _root_.stationarySeries p c j
    let chart := ![JetBounds.coordinate 0, JetBounds.coordinate 1, prev 0, prev 1]
    have hPack : ∀ k : Fin 4, (chart k).Encloses (packStationarySeries s k) order := by
      intro k
      fin_cases k
      · exact JetBounds.coordinate_sound 0 order
      · exact JetBounds.coordinate_sound 1 order
      · exact ih 0
      · exact ih 1
    have hConst : ∀ k : Fin 4, (packStationarySeries s k).constantCoeff = 0 := by
      intro k
      fin_cases k <;> simp [packStationarySeries, s, hs]
    have hCoordinates : chartCoordinates.toFinset = Finset.univ := by decide
    have hResidual := JetBounds.substitute_sound (coordinates := chartCoordinates)
      (by decide) hCoordinates (hp i) hPack hConst
    have hTerm := JetBounds.homogeneous_sound hResidual (j+1)
    have hScale := JetBounds.scale_sound (Bounds.inv_sound (hc i) (hnz i)) hTerm
    have hDone := JetBounds.dyadic_sound (JetBounds.sub_sound (ih i) hScale) bits
    simpa only [JetBounds.stationarySeries, _root_.stationarySeries, stationaryCorrection,
      stationaryResidual, smul_eq_C_mul, chart, s, prev] using hDone


end NymanTaylor
