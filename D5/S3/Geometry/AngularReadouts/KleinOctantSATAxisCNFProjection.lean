/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisCNFProjection
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisCNFProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A variable-or-constant projection of the generic triangle-site weight polynomial recovers the full signed-CNF assignment polynomial over the rationals without increasing arithmetic circuit size. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisWeightedDisjunction
import D5.S3.Combinatorics.AlgebraicComplexity.Matching.Projection

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisCNFProjection
open MvPolynomial Finset KleinOctantSATSharedAxisFaces KleinOctantSATAxisWeightedDisjunction
open KleinOctantSATAxisNineTriangleClause (triangleSum)
open scoped Classical
set_option autoImplicit false
variable {n m : ℕ}

abbrev Name (n m : ℕ) := Site n m × Axis
noncomputable def polynomial (f : Formula n m) : MvPolynomial (Name n m) ℚ :=
  triangleSum (ends f) (fun s a => X (s,a))

def replacement (p : Name n m) : Fin n ⊕ ℚ :=
  match p.1 with
  | .inl (.inl i) => ![.inr 1,.inl i,.inr 0] p.2
  | .inl (.inr _) => ![.inr 1,.inr 1,.inr 0] p.2
  | .inr _ => ![.inr 0,.inr (-1),.inr 1] p.2

private theorem leaf (s : Site n m) (a : Axis) : OmegaMatching.leaf (replacement (s,a)) =
    weights (fun i : Fin n => (X i : MvPolynomial (Fin n) ℚ)) s a := by
  rcases s with (i|i)|j <;> fin_cases a <;>
    simp [replacement,weights,KleinOctantSATAxisIncidenceSum.vertex,KleinOctantSATAxisNineTriangleClause.helper,OmegaMatching.leaf]

theorem project (f : Formula n m) : bind₁ (OmegaMatching.leaf ∘ replacement) (polynomial f) =
    witness f (fun i => (X i : MvPolynomial (Fin n) ℚ)) := by
  rw [←KleinOctantSATAxisWeightedDisjunction.exact]
  unfold polynomial triangleSum
  simp only [map_sum,map_prod,bind₁_X_right,Function.comp_apply,leaf]

theorem size_transfer (f : Formula n m) (s : ℕ) (h : Statement.Computes (polynomial f) s) :
    Statement.Computes (witness f (fun i => (X i : MvPolynomial (Fin n) ℚ))) s := by
  simpa only [project] using OmegaMatching.computes_project replacement h

theorem variable_count (n m : ℕ) : Fintype.card (Name n m)=3*(2*n+m) := by
  simp only [Name,Site,Rail,Axis,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
  omega

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisCNFProjection
