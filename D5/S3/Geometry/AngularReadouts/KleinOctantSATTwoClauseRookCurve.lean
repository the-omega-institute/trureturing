/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATTwoClauseRookCurve
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATTwoClauseRookCurve
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bound the degree of a marked independent-set curve by one per matrix row. Negative entries and empty-row markers use the same interpolation variable. -/
import D5.S3.Geometry.AngularReadouts.DiagonalSlotRooks
import D5.S3.Geometry.AngularReadouts.SignedPermanentInterpolation

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseRookCurve
open Finset Polynomial ThreeLiteralRookClauses
open DiagonalSlotRooks (boardEdges independent)
open ThreeLiteralReverseProjection (unflatten)
open SignedPermanentInterpolation (entry)
set_option autoImplicit false
variable {k : ℕ}
abbrev BoardModel (k : ℕ) := {a : Fin (Area k+k) → Bool // independent (boardEdges k) a}

noncomputable def leaf (A : Matrix (Fin k) (Fin k) ℚ) (s : Fin (Area k+k)) : ℚ[X] :=
  Sum.elim (fun c => entry (unflatten A c)) (fun _ => X) (finSumFinEquiv.symm s)
noncomputable def curve (A : Matrix (Fin k) (Fin k) ℚ) : ℚ[X] :=
  ∑ a : BoardModel k, ∏ s, if a.val s then leaf A s else 1

private noncomputable def row (A : Matrix (Fin k) (Fin k) ℚ) (a : BoardModel k) (i : Fin k) : ℚ[X] :=
  (∏ j, if a.val (old (cell i j)) then entry (A i j) else 1) * (if a.val (marker i) then X else 1)

private theorem split_rows (A : Matrix (Fin k) (Fin k) ℚ) (a : BoardModel k) :
    (∏ s, if a.val s then leaf A s else 1)=∏ i, row A a i := by
  rw [←finSumFinEquiv.prod_comp (fun s : Fin (Area k+k) => if a.val s then leaf A s else 1),
    Fintype.prod_sum_type]
  change (∏ s, if a.val (old s) then leaf A (old s) else 1) *
    (∏ i, if a.val (marker i) then leaf A (marker i) else 1)=_
  rw [←finProdFinEquiv.prod_comp (fun s : Fin (Area k) => if a.val (old s) then leaf A (old s) else 1),
    Fintype.prod_prod_type]
  simp only [row,Finset.prod_mul_distrib,leaf,old,ThreeLiteralRookClauses.marker,
    cell,unflatten,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
  rfl

private theorem row_degree (A : Matrix (Fin k) (Fin k) ℚ) (a : BoardModel k) (i : Fin k) :
    (row A a i).natDegree≤1 := by
  have ok := (marked_iff a.val).mp ((DiagonalSlotRooks.board_ok k a.val).mp a.property)
  by_cases used : ∃ j, a.val (old (cell i j))=true
  · obtain ⟨j,hj⟩ := used
    have single : (∏ l, if a.val (old (cell i l)) then entry (A i l) else 1)=entry (A i j) := by
      rw [Finset.prod_eq_single j,ite_eq_left hj]
      · intro l _ hlj
        exact ite_eq_right (fun hl => hlj (ok.1.1 i l j hl hj))
      · simp
    rw [row,single,ite_eq_right (by simp [ok.2 i j hj]),mul_one]
    unfold entry
    split_ifs
    · exact (natDegree_C_mul_le _ _).trans_eq natDegree_X
    · simp
  · have zero (j : Fin k) : a.val (old (cell i j))≠true := fun h => used ⟨j,h⟩
    simp only [row,ite_eq_right (zero _),prod_const_one,one_mul]
    cases h : a.val (marker i) <;> simp

theorem degree (A : Matrix (Fin k) (Fin k) ℚ) : (curve A).natDegree≤k := by
  apply natDegree_sum_le_of_forall_le
  intro a _
  rw [split_rows]
  apply (natDegree_prod_le _ _).trans
  simpa using Finset.sum_le_sum (s:=univ) (fun i _ => row_degree A a i)

theorem evaluate (A : Matrix (Fin k) (Fin k) ℚ) (t : ℚ) :
    (curve A).eval t=∑ a : BoardModel k, ∏ s, if a.val s then (leaf A s).eval t else 1 := by
  simp only [curve,eval_finsetSum,eval_prod]
  apply sum_congr rfl
  intro a _
  apply prod_congr rfl
  intro s _
  cases a.val s <;> simp

theorem at_signed (A : Matrix (Fin k) (Fin k) ℚ) : (curve A).eval (-1)=A.permanent := by
  have signed (s : Fin (Area k+k)) : (leaf A s).eval (-1)=ThreeLiteralReverseProjection.substitution A s := by
    obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective s
    cases u with
    | inl u =>
      simp only [leaf,ThreeLiteralReverseProjection.substitution,Equiv.symm_apply_apply,Sum.elim_inl]
      unfold entry
      split_ifs <;> simp
    | inr i => simp [leaf,ThreeLiteralReverseProjection.substitution]
  rw [evaluate]
  simp only [signed]
  exact DiagonalSlotRooks.independent_permanent A

theorem leaf_nonneg (A : Matrix (Fin k) (Fin k) ℚ) {t : ℚ} (ht : 0≤t) (s : Fin (Area k+k)) :
    0≤(leaf A s).eval t := by
  obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective s
  cases u with
  | inl c =>
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective c
    simp only [leaf,unflatten,Equiv.symm_apply_apply,Sum.elim_inl]
    exact SignedPermanentInterpolation.sample_nonneg A t ht i j
  | inr i => simpa [leaf] using ht

end D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseRookCurve
