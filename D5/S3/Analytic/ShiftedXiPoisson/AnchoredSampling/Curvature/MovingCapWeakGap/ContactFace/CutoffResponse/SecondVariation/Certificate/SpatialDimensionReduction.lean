/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/SpatialDimensionReduction
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Spatial Dimension Reduction for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.DerivativeSubstitution

open MvPolynomial Finsupp
namespace NymanTaylor
noncomputable section

private theorem pderiv_rename_of_omitted {ι κ : Type*} [DecidableEq κ]
    {f : ι → κ} {j : κ} (h : ∀ i, f i ≠ j) (p : MvPolynomial ι ℝ) :
    MvPolynomial.pderiv j (rename f p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add,hp,hq,add_zero]
  | mul_X p i hp => simp [MvPolynomial.pderiv_mul, hp, h i]

def retainSpatialOffset (Q : Fin 7 → BiPolynomial) : Fin 7 → MvPolynomial (Fin 3) ℝ :=
  fun i => if i = 6 then X 2 else rename Fin.castSucc (Q i)

theorem pderiv_retainSpatialOffset (Q : Fin 7 → BiPolynomial)
    (P : MvPolynomial (Fin 7) ℝ) :
    MvPolynomial.pderiv 2 (aeval (retainSpatialOffset Q) P) =
      aeval (retainSpatialOffset Q) (MvPolynomial.pderiv 6 P) := by
  apply pderiv_aeval_coordinate
  intro i
  by_cases hi : i = 6
  · subst i
    simp [retainSpatialOffset]
  · rw [retainSpatialOffset, ite_eq_right hi, pderiv_rename_of_omitted (f := Fin.castSucc)]
    · simp [hi]
    · intro j
      fin_cases j <;> decide

theorem pderiv_twice_retainSpatialOffset (Q : Fin 7 → BiPolynomial)
    (P : MvPolynomial (Fin 7) ℝ) :
    MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 (aeval (retainSpatialOffset Q) P)) =
      aeval (retainSpatialOffset Q) (MvPolynomial.pderiv 6 (MvPolynomial.pderiv 6 P)) := by
  rw [pderiv_retainSpatialOffset, pderiv_retainSpatialOffset]


end
end NymanTaylor
