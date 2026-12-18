/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/CheckedSqrtCandidate
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/CancellationRayCertified.cancellation_ray_certified; instance=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/PolarVerifiedInterval.cancelling_coefficient_interval
   digest: Checked Sqrt Candidate for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.JetRounding

namespace NymanTaylor

def dyadicSqrtCandidate (I : Bounds) (bits : ℕ) : Bounds :=
  let scale : ℕ := 2^bits
  let lower := (Int.floor (I.lo * (scale : ℚ)^2)).toNat.sqrt
  let upper := (Int.ceil (I.hi * (scale : ℚ)^2)).toNat.sqrt + 1
  ⟨(lower : ℚ)/scale, (upper : ℚ)/scale⟩

def checkedSqrtCandidate (I : Bounds) (bits : ℕ) : Option Bounds :=
  let root := dyadicSqrtCandidate I bits
  if I.sqrtCheck root then some root else none

theorem checkedSqrtCandidate_sound {I root : Bounds} {bits : ℕ} {x : ℝ}
    (h : checkedSqrtCandidate I bits = some root) (hx : I.Holds x) :
    root.Holds √x := by
  simp only [checkedSqrtCandidate] at h
  split at h
  · next hTest =>
    simp only [Option.some.injEq] at h
    subst root
    exact Bounds.sqrt_sound hx hTest
  · contradiction


end NymanTaylor
