/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/ReducedSpatialAverage
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Reduced Spatial Average for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.SpatialDimensionReduction
import Mathlib.Algebra.MvPolynomial.Funext

open MvPolynomial Finsupp
namespace NymanTaylor
noncomputable section

def restoreSpatialOffset (Q : Fin 7 → BiPolynomial) : Fin 3 → BiPolynomial :=
  ![X 0, X 1, Q 6]

private theorem evaluate_retainSpatialOffset
    (P : MvPolynomial (Fin 7) ℝ) (Q : Fin 7 → BiPolynomial) (x : Fin 2 → ℝ) (u : ℝ) :
    let V := restoreSpatialOffset Q
    ((aeval (retainSpatialOffset Q)) P).eval
      (fun i => if i = 2 then u*(V i).eval x else (V i).eval x) =
    P.eval (fun i => if i = 6 then u*(Q i).eval x else (Q i).eval x) := by
  intro V
  let z := fun i : Fin 3 => if i = 2 then u*(V i).eval x else (V i).eval x
  change (aeval z) ((aeval (retainSpatialOffset Q)) P) = _
  rw [MvPolynomial.comp_aeval_apply]
  have hz (j : Fin 2) : z j.castSucc = x j := by
    fin_cases j <;> simp [z,V,restoreSpatialOffset]
  have hLast : z 2 = u*(Q 6).eval x := by
    simp [z,V,restoreSpatialOffset]
  have hfun : (fun i => (aeval z) (retainSpatialOffset Q i)) =
      (fun i => if i = 6 then u*(Q i).eval x else (Q i).eval x) := by
    funext i
    by_cases hi : i = 6
    · subst i
      simpa [retainSpatialOffset] using hLast
    · rw [retainSpatialOffset, ite_eq_right hi, ite_eq_right hi, MvPolynomial.aeval_rename]
      have hProj : z ∘ (Fin.castSucc : Fin 2 → Fin 3) = x := funext hz
      rw [hProj]
      rfl
  rw [hfun]
  rfl

theorem spatialAverage_retainSpatialOffset (P : MvPolynomial (Fin 7) ℝ)
    (Q : Fin 7 → BiPolynomial) (a b : ℝ) :
    spatialAveragePolynomial (6:Fin 7) a b P Q =
      spatialAveragePolynomial (2:Fin 3) a b (aeval (retainSpatialOffset Q) P)
        (restoreSpatialOffset Q) := by
  apply MvPolynomial.funext
  intro x
  rw [eval_spatialAveragePolynomial, eval_spatialAveragePolynomial]
  apply intervalIntegral.integral_congr
  intro u _
  simpa only [evaluate_retainSpatialOffset] 


end
end NymanTaylor
