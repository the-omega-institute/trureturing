/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATTwoClauseDiagonalCurve
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATTwoClauseDiagonalCurve
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Factor the actual marked-board query on a nonnegative diagonal matrix as a product of row factors, including the zero-order board. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseDiagonalModels

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseDiagonalCurve
open Finset Polynomial ThreeLiteralRookClauses
open KleinOctantSATTwoClauseRookCurve (BoardModel curve leaf)
open KleinOctantSATTwoClauseDiagonalModels (bits model readRow)
set_option autoImplicit false
variable {k : ℕ}

private noncomputable def value (d : Fin k → ℚ) (t : ℚ) (a : BoardModel k) :=
  ∏ s, if a.val s then (leaf (Matrix.diagonal d) s).eval t else 1

private theorem square (d : Fin k → ℚ) (hd : ∀ i, 0≤d i) (t : ℚ) (i j : Fin k) :
    (leaf (Matrix.diagonal d) (old (cell i j))).eval t=if i=j then d i else 0 := by
  simp only [leaf,old,cell,Equiv.symm_apply_apply,Sum.elim_inl,ThreeLiteralReverseProjection.unflatten]
  by_cases h : i=j
  · subst j; simp [SignedPermanentInterpolation.entry,not_lt.mpr (hd i)]
  · simp [h,SignedPermanentInterpolation.entry]

private theorem marker_value (d : Fin k → ℚ) (t : ℚ) (i : Fin k) :
    (leaf (Matrix.diagonal d) (marker i)).eval t=t := by simp [leaf,marker]

private def stateValue (d t : ℚ) (s : Fin 3) := if s=2 then d else if s=1 then t else 1

private theorem at_model (d : Fin k → ℚ) (hd : ∀ i, 0≤d i) (t : ℚ) (s : Fin k → Fin 3) :
    value d t (model s)=∏ i, stateValue (d i) t (s i) := by
  let v := fun x => if bits s x then (leaf (Matrix.diagonal d) x).eval t else 1
  change (∏ x, v x)=_
  rw [←finSumFinEquiv.prod_comp v,Fintype.prod_sum_type]
  change (∏ c : Fin (Area k), v (old c))*(∏ i : Fin k, v (marker i))=_
  rw [←finProdFinEquiv.prod_comp (fun c : Fin (Area k) => v (old c)),Fintype.prod_prod_type,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  change (∏ j, v (old (cell i j)))*v (marker i)=_
  rw [prod_eq_single i]
  · simp only [v,KleinOctantSATTwoClauseDiagonalModels.grid,KleinOctantSATTwoClauseDiagonalModels.mark,
      true_and,decide_eq_true_eq,square d hd,ite_true,marker_value]
    generalize s i=u
    fin_cases u <;> simp [stateValue]
  · intro j _ h
    simp [v,h.symm]
  · simp

theorem evaluate (d : Fin k → ℚ) (hd : ∀ i, 0≤d i) (t : ℚ) :
    (curve (Matrix.diagonal d)).eval t=∏ i, (1+t+d i) := by
  classical
  let image := univ.image (@model k)
  have zero (a : BoardModel k) (_ : a∈univ) (ha : a∉image) : value d t a=0 := by
    by_contra hn
    have diagonal (i j : Fin k) (hij : i≠j) : a.val (old (cell i j))=false := by
      cases h : a.val (old (cell i j)) with
      | false => rfl
      | true =>
        apply False.elim (hn ?_)
        exact prod_eq_zero (mem_univ (old (cell i j))) (by simp [h,square d hd,hij])
    exact ha (mem_image.mpr ⟨readRow a,mem_univ _,KleinOctantSATTwoClauseDiagonalModels.recover a diagonal⟩)
  rw [KleinOctantSATTwoClauseRookCurve.evaluate]
  change (∑ a, value d t a)=_
  rw [←sum_subset (subset_univ image) zero]
  unfold image
  rw [sum_image (fun _ _ _ _ h => by simpa only [KleinOctantSATTwoClauseDiagonalModels.read_model] using congrArg readRow h)]
  simp only [at_model d hd]
  rw [←Fintype.prod_sum (fun i u => stateValue (d i) t u)]
  apply prod_congr rfl
  intro i _
  simp [Fin.sum_univ_three,stateValue]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseDiagonalCurve
