/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/MultiplicationReplay
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/CancellationRayCertified.cancellation_ray_certified; instance=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/PolarVerifiedInterval.cancelling_coefficient_interval
   digest: Exact multiplication replay with a zero-product shortcut. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.JetTableCheck

namespace NymanTaylor

private def mulWithZero (I J : Bounds) : Bounds :=
  if I = constantBounds 0 ∨ J = constantBounds 0 then constantBounds 0
  else I.mul J

private theorem mulWithZero_eq (I J : Bounds) : mulWithZero I J = I.mul J := by
  unfold mulWithZero
  split
  · rename_i h
    rcases h with h | h
    · subst I
      simp [Bounds.mul, constantBounds]
    · subst J
      simp [Bounds.mul, constantBounds]
  · rfl

private def mulReplay {d : ℕ} (I J : JetBounds (Fin d)) : JetBounds (Fin d) :=
  fun m => boundedSum (coefficientSplits m) (fun (a,b) => mulWithZero (I a) (J b))

private theorem mulReplay_eq {d : ℕ} (I J : JetBounds (Fin d)) :
    mulReplay I J = I.mul J := by
  funext m
  simp only [mulReplay, JetBounds.mul, mulWithZero_eq]

theorem mulReplay_sound {d n : ℕ} {I J K : JetBounds (Fin d)}
    {p q : MvPowerSeries (Fin d) ℝ} (hp : I.Encloses p n) (hq : J.Encloses q n)
    (check : jetTableRefines n (mulReplay I J) K = true) : K.Encloses (p*q) n := by
  rw [mulReplay_eq] at check
  exact jetTableRefines_sound (JetBounds.mul_sound hp hq) check

end NymanTaylor
