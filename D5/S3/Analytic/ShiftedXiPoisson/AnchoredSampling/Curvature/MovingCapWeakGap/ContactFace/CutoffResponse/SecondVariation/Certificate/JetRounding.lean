/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/JetRounding
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/CancellationRayCertified.cancellation_ray_certified; instance=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/PolarVerifiedInterval.cancelling_coefficient_interval
   digest: Jet Rounding for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.JetExpressionCertificate
import Mathlib.Data.Rat.Floor

open Finsupp

namespace NymanTaylor

def _root_.Bounds.dyadic (bits : ℕ) (I : Bounds) : Bounds :=
  let scale : ℚ := 2^bits
  ⟨(⌊I.lo*scale⌋ : ℤ)/scale, (⌈I.hi*scale⌉ : ℤ)/scale⟩

theorem _root_.Bounds.dyadic_refines (bits : ℕ) (I : Bounds) :
    I.refines (I.dyadic bits) = true := by
  change decide (_ ∧ _) = true
  apply decide_eq_true
  let scale : ℚ := 2^bits
  have hs : 0 < scale := by dsimp [scale]; positivity
  change (⌊I.lo*scale⌋ : ℤ)/scale ≤ I.lo ∧ I.hi ≤ (⌈I.hi*scale⌉ : ℤ)/scale
  exact ⟨(div_le_iff₀ hs).2 (Int.floor_le (I.lo*scale)),
    (le_div_iff₀ hs).2 (Int.le_ceil (I.hi*scale))⟩

def JetBounds.dyadic {ι : Type*} (I : JetBounds ι) (bits : ℕ) : JetBounds ι :=
  fun m => (I m).dyadic bits

theorem JetBounds.dyadic_sound {ι : Type*} {I : JetBounds ι} {p : MvPowerSeries ι ℝ}
    {n : ℕ} (h : I.Encloses p n) (bits : ℕ) :
    (I.dyadic bits).Encloses p n := by
  intro m hm
  exact Bounds.of_refines (h m hm) (Bounds.dyadic_refines bits (I m))


end NymanTaylor
