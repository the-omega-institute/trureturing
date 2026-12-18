/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/JetTableExpression
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/CancellationRayCertified.cancellation_ray_certified; instance=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/PolarVerifiedInterval.cancelling_coefficient_interval
   digest: Jet Table Expression for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.JetTableCheck

open Finset Finsupp MvPowerSeries
open NymanTaylor (normalizedBinomial_constantCoeff)

namespace NymanTaylor

theorem replayReciprocal_expression_sound {d n : ℕ} {input result : JetBounds (Fin d)}
    {e : TaylorExpression (Fin d)} (h : input.Encloses e.series n) (hn : 0 < n)
    (hCheck : replayReciprocal n input result = true) :
    result.Encloses (TaylorExpression.inv e).series n := by
  have hc : (input 0).Holds e.series.constantCoeff := by
    simpa [coeff_zero_eq_constantCoeff] using h 0 (by simpa)
  have hAvoid : (input 0).avoidsZero = true := (Bool.and_eq_true_iff.mp hCheck).1
  have hNonzero : e.series.constantCoeff ≠ 0 := by
    rcases of_decide_eq_true hAvoid with hPos | hNeg
    · exact ((show (0:ℝ) < (input 0).lo by exact_mod_cast hPos).trans_le hc.1).ne'
    · exact (hc.2.trans_lt (show ((input 0).hi:ℝ) < 0 by exact_mod_cast hNeg)).ne
  simpa only [TaylorExpression.series, ← expression_series_constantCoeff,
    inverseBinomial_eq_inv _ hNonzero] using replayReciprocal_sound h hn hCheck

theorem replaySquareRoot_expression_sound {d n : ℕ} {input result : JetBounds (Fin d)}
    {e : TaylorExpression (Fin d)} (h : input.Encloses e.series n) (hn : 0 < n)
    (hCheck : replaySquareRoot n input result = true) :
    result.Encloses (TaylorExpression.sqrt e).series n := by
  let p := e.series
  let q := C (Real.sqrt p.constantCoeff) * normalizedBinomial p.constantCoeff (1/2) p
  have hq : q.constantCoeff = Real.sqrt p.constantCoeff := by
    simp [q, normalizedBinomial_constantCoeff]
  have hSigns : (input 0).sqrtCheck (result 0) = true ∧
      ((constantBounds 2).mul (result 0)).avoidsZero = true :=
    Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hCheck).1
  have hc : (input 0).Holds p.constantCoeff := by
    simpa [p, coeff_zero_eq_constantCoeff] using h 0 (by simpa)
  have hs := Bounds.sqrt_sound hc hSigns.1
  have hd := Bounds.mul_sound (constantBounds_sound 2) hs
  have hStrict : 0 < p.constantCoeff := by
    rw [← Real.sqrt_pos]
    apply lt_of_le_of_ne (Real.sqrt_nonneg _)
    intro hZero
    rw [← hZero, mul_zero] at hd
    rcases of_decide_eq_true hSigns.2 with hLo | hHi
    · have hPos : (0:ℝ) < ((constantBounds 2).mul (result 0)).lo := by exact_mod_cast hLo
      exact (hPos.trans_le hd.1).false
    · have hNeg : (((constantBounds 2).mul (result 0)).hi:ℝ) < 0 := by exact_mod_cast hHi
      exact (hd.2.trans_lt hNeg).false
  have hDone := replaySquareRoot_sound h (q := q) hn (sqrtBinomial_mul_self p hStrict) hq hCheck
  simpa only [TaylorExpression.series, ← expression_series_constantCoeff, p, q] using hDone


end NymanTaylor
