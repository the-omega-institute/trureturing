/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATSignedBoardMultiaffine
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATSignedBoardMultiaffine
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Represent the file sample on each matrix sign pattern as a polynomial of individual degree at most one in the entry magnitudes. The same representation at minus one gives the permanent. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseFixedNodes

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedBoardMultiaffine
open Finset ThreeLiteralRookClauses MvPolynomial
open KleinOctantSATTwoClauseRookCurve (BoardModel curve leaf)
open KleinOctantSATTwoClauseFixedNodes (fileValue)
set_option autoImplicit false
variable {k : ℕ}

abbrev Cells (k : ℕ) := Fin (Area k)
abbrev BoardPoly (k : ℕ) := MvPolynomial (Cells k) ℚ

def board (s : Cells k → Bool) (x : Cells k → ℚ) : Matrix (Fin k) (Fin k) ℚ :=
  fun i j => if s (cell i j) then -x (cell i j) else x (cell i j)

private def weight (s : Cells k → Bool) (t : ℚ) (c : Cells k) := if s c then t else 1

noncomputable def sample (s : Cells k → Bool) (t : ℚ) : BoardPoly k :=
  ∑ a : BoardModel k, C (∏ i, if a.val (marker i) then t else 1) *
    ∏ c, if a.val (old c) then C (weight s t c)*X c else 1

private theorem cell_value (s : Cells k → Bool) {x : Cells k → ℚ} (hx : ∀ c,0≤x c)
    (t : ℚ) (c : Cells k) : (leaf (board s x) (old c)).eval t=weight s t c*x c := by
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective c
  simp only [leaf,old,Equiv.symm_apply_apply,Sum.elim_inl,ThreeLiteralReverseProjection.unflatten,
    board,cell,weight,SignedPermanentInterpolation.entry]
  let c : Cells k := finProdFinEquiv (i,j)
  change Polynomial.eval t (SignedPermanentInterpolation.entry (if s c then -x c else x c))=(if s c then t else 1)*x c
  cases s c
  · simp [SignedPermanentInterpolation.entry,not_lt.mpr (hx c)]
  · rcases (hx c).eq_or_lt with hz | hp
    · simp [SignedPermanentInterpolation.entry,←hz]
    · simp [SignedPermanentInterpolation.entry,hp]; ring

theorem evaluate (s : Cells k → Bool) {x : Cells k → ℚ} (hx : ∀ c,0≤x c) (t : ℚ) :
    eval x (sample s t)=(curve (board s x)).eval t := by
  rw [KleinOctantSATTwoClauseRookCurve.evaluate]
  simp only [sample,map_sum,map_mul,eval_C,map_prod]
  apply sum_congr rfl
  intro a _
  rw [←finSumFinEquiv.prod_comp (fun slot : Fin (Area k+k) =>
    if a.val slot then (leaf (board s x) slot).eval t else 1),Fintype.prod_sum_type,mul_comm]
  congr 1
  · apply prod_congr rfl
    intro c _
    change _=if a.val (old c) then _ else _
    cases a.val (old c) <;> simp
    exact (cell_value s hx t c).symm
  · apply prod_congr rfl
    intro i _
    change _=if a.val (marker i) then _ else _
    cases a.val (marker i) <;> simp [leaf]

theorem file (s : Cells k → Bool) {x : Cells k → ℚ} (hx : ∀ c,0≤x c) (t : ℚ) :
    eval x (sample s t)=fileValue (board s x) t := by
  simpa only [fileValue,KleinOctantSATTwoClauseNonnegativeQueries.sample,Option.getD_some] using evaluate s hx t

theorem permanent (s : Cells k → Bool) {x : Cells k → ℚ} (hx : ∀ c,0≤x c) :
    eval x (sample s (-1))=(board s x).permanent :=
  (evaluate s hx (-1)).trans (KleinOctantSATTwoClauseRookCurve.at_signed _)

theorem multiaffine (s : Cells k → Bool) (t : ℚ) (i : Cells k) :
    (sample s t).degreeOf i≤1 := by
  apply (degreeOf_sum_le ..).trans
  apply Finset.sup_le
  intro a _
  apply (degreeOf_C_mul_le ..).trans
  apply (degreeOf_prod_le ..).trans
  calc
    _ ≤ ∑ c : Cells k, if i=c then 1 else 0 := by
      apply sum_le_sum
      intro c _
      cases a.val (old c) <;> simp only [Bool.false_eq_true,ite_false,ite_true]
      · simp
      · exact (degreeOf_C_mul_le ..).trans_eq (degreeOf_X ..)
    _ = 1 := by simp

theorem represent (A : Matrix (Fin k) (Fin k) ℚ) :
    ∃ (s : Cells k → Bool) (x : Cells k → ℚ), (∀ c,0≤x c) ∧ board s x=A := by
  let f := ThreeLiteralReverseProjection.unflatten A
  refine ⟨fun c => decide (f c<0),fun c => |f c|,fun _ => abs_nonneg _,?_⟩
  funext i j
  simp only [board,f,cell,ThreeLiteralReverseProjection.unflatten,Equiv.symm_apply_apply,decide_eq_true_eq]
  split_ifs with neg
  · simp [abs_of_neg neg]
  · exact abs_of_nonneg (le_of_not_gt neg)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedBoardMultiaffine
