/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATArrowBoardSum
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATArrowBoardSum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Evaluate supported first-row boards by summing over a chosen rook column and independent legal states of each row. Zero-weight off-support assignments contribute nothing. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATArrowBoardModels

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATArrowBoardSum
open Finset Polynomial ThreeLiteralRookClauses
open KleinOctantSATTwoClauseRookCurve (BoardModel leaf curve)
open KleinOctantSATArrowBoardModels
open SignedPermanentInterpolation (entry)
set_option autoImplicit false
variable {d : ℕ}

def weightedMatrix (a weight : I d → ℚ) : Matrix (I d) (I d) ℚ :=
  fun i j => if i=0 then a j else if i=j then weight i else 0

abbrev matrix (a : I d → ℚ) := weightedMatrix a (fun i => (i.val:ℚ))

noncomputable def top (a : I d → ℚ) (t : ℚ) : Option (I d) → ℚ
  | none => 1
  | some j => (entry (a j)).eval t

def weightedPiece (weight : I d → ℚ) (t : ℚ) (i : I d) (z : Fin 3) : ℚ := if z=1 then t else if z=2 then weight i else 1

abbrev piece (t : ℚ) := weightedPiece (d:=d) (fun i => (i.val:ℚ)) t

private noncomputable def value (a weight : I d → ℚ) (t : ℚ) (m : BoardModel (d+1)) :=
  ∏ s, if m.val s then (leaf (weightedMatrix a weight) s).eval t else 1

private theorem square (a weight : I d → ℚ) (i j : I d) : leaf (weightedMatrix a weight) (old (cell i j))=entry (weightedMatrix a weight i j) := by
  simp only [leaf,old,cell,Equiv.symm_apply_apply,Sum.elim_inl,ThreeLiteralReverseProjection.unflatten]

private theorem at_code (a weight : I d → ℚ) (hw : ∀ i, 0≤weight i) (t : ℚ) (u : Code d) :
    value a weight t (model u)=top a t u.val.1*∏ i, weightedPiece weight t i (u.val.2 i) := by
  let x := u.val
  let v := fun s => if bits x s then (leaf (weightedMatrix a weight) s).eval t else 1
  change (∏ s, v s)=_
  rw [←finSumFinEquiv.prod_comp v,Fintype.prod_sum_type]
  change (∏ c, v (old c))*(∏ i, v (marker i))=_
  rw [←finProdFinEquiv.prod_comp (fun c => v (old c)),Fintype.prod_prod_type,←prod_mul_distrib]
  have row (i : I d) : (∏ j, v (old (cell i j)))*v (marker i)=
      (if i=0 then top a t x.1 else 1)*weightedPiece weight t i (x.2 i) := by
    have good := u.property i
    by_cases hi : i=0
    · subst i
      cases hp : x.1 with
      | none =>
        have ne : x.2 0≠2 := by simpa [allow,hp,x] using good
        have mk : (leaf (weightedMatrix a weight) (marker (0 : I d))).eval t=t := by simp [leaf,marker]
        simp [v,occupied,hp,mk,top,weightedPiece,ne]
      | some j =>
        have zero : x.2 0=0 := by change allow x.1 0 (x.2 0) at good; simpa [allow,hp] using good
        rw [prod_eq_single j]
        · simp [v,occupied,hp,zero,top,weightedPiece,square,weightedMatrix]
        · intro k _ hk; simp [v,occupied,hp,Ne.symm hk]
        · simp
    · rw [prod_eq_single i]
      · simp only [v,grid,occupied,hi,ite_false,true_and,decide_eq_true_eq,mark,square,weightedMatrix,ite_true]
        simp only [leaf,marker,Equiv.symm_apply_apply,Sum.elim_inr,eval_X,entry,not_lt.mpr (hw i)]
        generalize x.2 i=z
        fin_cases z <;> simp [weightedPiece]
      · intro k _ hk; simp [v,occupied,hi,Ne.symm hk]
      · simp
  change (∏ i : I d, (∏ j : I d, v (old (cell i j)))*v (marker i))=_
  simp_rw [row]
  rw [prod_mul_distrib]
  simp [x]

private theorem off (a weight : I d → ℚ) (t : ℚ) (m : BoardModel (d+1)) (bad : ¬Supported m) : value a weight t m=0 := by
  unfold Supported at bad
  push Not at bad
  obtain ⟨i,j,hi,hj,h⟩ := bad
  apply prod_eq_zero (mem_univ (old (cell i j)))
  simp [h,square,weightedMatrix,hi,hj,entry]

/-- A forbidden local state has zero contribution to the unrestricted product. -/
noncomputable def weightedLocal (weight : I d → ℚ) (t : ℚ) (p : Option (I d)) (i : I d) (z : Fin 3) : ℚ := by
  classical exact if allow p i z then weightedPiece weight t i z else 0

noncomputable abbrev localWeight (t : ℚ) := weightedLocal (d:=d) (fun i => (i.val:ℚ)) t

theorem grouped_weighted (a weight : I d → ℚ) (hw : ∀ i, 0≤weight i) (t : ℚ) :
    (curve (weightedMatrix a weight)).eval t=∑ p : Option (I d),top a t p*∏ i, ∑ z : Fin 3, weightedLocal weight t p i z := by
  classical
  rw [KleinOctantSATTwoClauseRookCurve.evaluate]
  change (∑ m, value a weight t m)=_
  let image := univ.image (@model d)
  have zero : ∀ m∈univ, m∉image → value a weight t m=0 := by
    intro m _ hm
    apply off
    exact fun h => hm (mem_image.mpr ⟨read m,mem_univ _,recover m h⟩)
  rw [←sum_subset (subset_univ image) zero]
  unfold image
  rw [sum_image (fun _ _ _ _ h => by simpa only [read_model] using congrArg read h)]
  let w (x : Config d) := top a t x.1*∏ i, weightedLocal weight t x.1 i (x.2 i)
  have restricted : (∑ u : Code d, value a weight t (model u))=∑ u : Code d, w u.val := by
    apply sum_congr rfl
    intro u _
    simp only [at_code a weight hw,w,weightedLocal,ite_eq_left (u.property _)]
  rw [restricted,←Finset.sum_subtype (univ.filter Good) (fun x => by simp) w]
  have extend : (∑ x ∈ univ.filter (@Good d), w x)=∑ x, w x := by
    apply sum_subset (filter_subset _ _)
    intro x _ hx
    have bad : ¬∀ i, allow x.1 i (x.2 i) := fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    obtain ⟨i,hi⟩ := not_forall.mp bad
    simp only [w,mul_eq_zero]
    exact Or.inr (prod_eq_zero (mem_univ i) (by simp [weightedLocal,hi]))
  rw [extend,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro p _
  simp only [w,←mul_sum,Fintype.prod_sum]

theorem grouped (a : I d → ℚ) (t : ℚ) :
    (curve (matrix a)).eval t=∑ p : Option (I d),top a t p*∏ i, ∑ z : Fin 3, localWeight t p i z :=
  grouped_weighted a _ (fun i => Nat.cast_nonneg i.val) t

end D5.S3.Geometry.AngularReadouts.KleinOctantSATArrowBoardSum
