/- GID: D5/S3/Geometry/AngularReadouts/GridEdgeProjection
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/GridEdgeProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Giving each edge an independent variable produces a polynomial whose coefficient and variable substitution is exactly the matrix permanent over the rationals. -/
import D5.S3.Geometry.AngularReadouts.GridEdgePermanent

namespace D5.S3.Geometry.AngularReadouts.GridEdgeProjection
open D5.S3.Geometry.AngularReadouts
open D5.S3.Geometry.AngularReadouts.TwoSquareTransfer
open GridIncidence GridPortPartition MvPolynomial
open scoped Classical
set_option autoImplicit false
variable {n : ℕ}

private noncomputable def slope (h : Active n → Address) (e : EdgeId n) : ℚ :=
  coupling 2 (addressAt h (recordEnds e).1) (addressAt h (recordEnds e).2) - 1

/-- One independent indeterminate per edge, with every active vertex summed freely. -/
noncomputable def polynomial (n : ℕ) : MvPolynomial (EdgeId n) ℚ :=
  ∑ h : Active n → Address, ∏ e : EdgeId n, (1 + (X e - 1) * C (slope h e))

/-- A fixed edge is specialized to its rational coefficient; a data edge retains its
matrix indeterminate. The combinatorial label is shared with the executable export. -/
noncomputable def substitution (e : EdgeId n) : MvPolynomial (Cell n) ℚ :=
  (label e).elim C X

private theorem eval_substitution (v : Cell n → ℚ) (e : EdgeId n) :
    eval v (substitution e) = (label e).elim id v := by
  unfold substitution
  cases label e <;> simp

private theorem affine (t : ℚ) (i j : Address) : 1+(t-1)*(coupling 2 i j-1) = coupling t i j := by
  unfold coupling
  ring

theorem eval_projection (v : Cell n → ℚ) :
    eval v (eval₂Hom C substitution (polynomial n)) = GridPortPartition.partition v := by
  rw [partition_records]
  simp only [polynomial,map_sum,map_prod,map_add,map_mul,map_one,map_sub,eval₂Hom_X',eval₂Hom_C,
    eval_C,eval_substitution,slope,affine]

theorem projection_eq_permanent (n : ℕ) :
    eval₂Hom C substitution (polynomial n) =
      (Matrix.of (fun i j : Fin n => (X (i,j) : MvPolynomial (Cell n) ℚ))).permanent := by
  let : Infinite ℚ := Infinite.of_injective (fun k : ℕ => (k : ℚ)) Nat.cast_injective
  apply MvPolynomial.funext
  intro v
  rw [eval_projection]
  simpa only [Matrix.permanent,Matrix.of_apply,map_sum,map_prod,eval_X] using
    GridEdgePermanent.partition_eq_permanent (Matrix.of fun i j : Fin n => v (i,j))

end D5.S3.Geometry.AngularReadouts.GridEdgeProjection
