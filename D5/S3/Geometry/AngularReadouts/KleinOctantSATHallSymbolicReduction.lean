/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallSymbolicReduction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallSymbolicReduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An identity over the rational polynomial ring expresses the generic permanent as a fixed affine combination of full Hall polynomials under explicit affine substitutions. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallOracleReduction

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallSymbolicReduction
set_option autoImplicit false

open Finset MvPolynomial KleinOctantSATBalancedCellPacking KleinOctantSATHallRectangles
open KleinOctantSATHallThreshold KleinOctantSATHallEdgeSieve KleinOctantSATHallPaddedRectangles
open KleinOctantSATHallSieveInterpolation KleinOctantSATHallPaddedQueries InterpolationBinaryWeights
open scoped Classical
variable {n : ℕ}

/-- Original rows and columns carry the scaled generic matrix. Auxiliary entries are constants. -/
noncomputable def leaf (z : ℚ) (F : Mask n) (p : Cell (n+n)) : MvPolynomial (Cell n) ℚ :=
  match number.symm p.1, number.symm p.2 with
  | .inl i, .inl j => C (-z) * X (i,j)
  | i, j => if allowedRow F i ∧ allowedCol F j then 0 else 1

private theorem eval_leaf (v : Cell n → ℚ) (z : ℚ) (F : Mask n) (p : Cell (n+n)) :
    eval v (leaf z F p) = entry (Matrix.of fun i j => v (i,j)) z F p := by
  obtain ⟨a,b⟩ := p
  obtain ⟨i,rfl⟩ := number.surjective a
  obtain ⟨j,rfl⟩ := number.surjective b
  cases i with
  | inl i =>
    cases j with
    | inl j => simp [leaf,entry,core,allowedRow,allowedCol]; ring
    | inr j => by_cases h : Sum.inr j∈F <;> simp [leaf,entry,core,allowedRow,allowedCol,h]
  | inr i =>
    cases j with
    | inl j => by_cases h : Sum.inl i∈F <;> simp [leaf,entry,core,allowedRow,allowedCol,h]
    | inr j =>
      by_cases h : Sum.inl i∈F ∧ Sum.inr j∈F <;> simp [leaf,entry,core,allowedRow,allowedCol,h]

noncomputable def symbolicAnswer (z : ℚ) (F : Mask n) : MvPolynomial (Cell n) ℚ :=
  1 - aeval (leaf z F) (polynomial (bank (n+n) n))

private theorem eval_answer (v : Cell n → ℚ) (z : ℚ) (F : Mask n) :
    eval v (symbolicAnswer z F) = answer (Matrix.of fun i j => v (i,j)) z F := by
  simp only [symbolicAnswer, answer, polynomial, map_sub, map_one, map_sum, map_prod, aeval_X, eval_leaf]

/-- This equality holds in the polynomial ring, including for the empty matrix. -/
theorem permanent_identity (n : ℕ) :
    (Matrix.of fun i j : Fin n => (X (i,j) : MvPolynomial (Cell n) ℚ)).permanent =
      ∑ j : Fin (n*n+1), C (multiplier j) *
        (1 - ∑ d : Fin (2*n), C (weight (Fin.succ d) : ℚ) *
          symbolicAnswer (SignedPermanentInterpolation.node j) (free n (d.val+1))) := by
  let : Infinite ℚ := Infinite.of_injective (fun k : ℕ => (k:ℚ)) Nat.cast_injective
  apply MvPolynomial.funext
  intro v
  simpa only [Matrix.permanent, Matrix.of_apply, map_sum, map_prod, eval_X, map_mul,
    map_sub, eval_C, map_one, eval_answer] using
    KleinOctantSATHallOracleReduction.reduction (Matrix.of fun i j => v (i,j))


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallSymbolicReduction
