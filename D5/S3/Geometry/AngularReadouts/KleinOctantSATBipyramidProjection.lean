/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATBipyramidProjection
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATBipyramidProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The generic all-vertex polynomial for edge-paired bipyramid triangles projects onto the signed CNF witness polynomial and the permanent over Q, preserving the division-free gate bound. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidGluing
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisCNFProjection

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidProjection
open MvPolynomial KleinOctantSATSharedAxisFaces KleinOctantSATAxisFacePropagation
open KleinOctantSATBipyramidGluing
open KleinOctantSATAxisClosedEdges (Paired)
open KleinOctantSATAxisNineTriangleClause (triangleSum)
open scoped Classical
set_option autoImplicit false
variable {V E I : Type} [Fintype V] [Fintype E]

abbrev Name (V E : Type) := Vertex V E × Axis

noncomputable def polynomial (d : E → V × V) : MvPolynomial (Name V E) ℚ :=
  ∑ a : Solution (faces d), ∏ v,X (v,a.val v)

def replacement (g : V × Axis → I ⊕ ℚ) (x : Name V E) : I ⊕ ℚ :=
  match x.1 with
  | .inl v => g (v,x.2)
  | .inr _ => .inr 1

theorem specialize (d : E → V × V) (g : V × Axis → I ⊕ ℚ) :
    bind₁ (OmegaMatching.leaf ∘ replacement g) (polynomial d) =
      triangleSum d (fun v a => OmegaMatching.leaf (g (v,a))) := by
  unfold polynomial triangleSum
  simp only [map_sum,map_prod,bind₁_X_right,Function.comp_apply]
  simp only [Vertex,Fintype.prod_sum_type,replacement,OmegaMatching.leaf,Sum.elim_inr,map_one,Finset.prod_const_one,mul_one]
  exact (KleinOctantSATBipyramidGluing.weighted d (fun v a => OmegaMatching.leaf (g (v,a)))).trans (KleinOctantSATSharedAxisFaces.weighted d (fun v a => OmegaMatching.leaf (g (v,a)))).symm

namespace CNF
open KleinOctantSATAxisWeightedDisjunction
variable {n m : ℕ}

theorem paired_faces (f : Formula n m) : Paired (faces (ends f)) := by
  apply paired
  rintro (i|⟨j,t⟩) <;> simp [ends]

theorem project (f : Formula n m) :
    bind₁ (OmegaMatching.leaf ∘ replacement KleinOctantSATAxisCNFProjection.replacement)
      (polynomial (ends f)) = witness f (fun i => (X i : MvPolynomial (Fin n) ℚ)) := by
  rw [specialize,←KleinOctantSATAxisCNFProjection.project]
  unfold KleinOctantSATAxisCNFProjection.polynomial triangleSum
  simp only [map_sum,map_prod,bind₁_X_right,Function.comp_apply]

theorem size_transfer (f : Formula n m) {s : ℕ} (h : Statement.Computes (polynomial (ends f)) s) :
    Statement.Computes (witness f (fun i => (X i : MvPolynomial (Fin n) ℚ))) s := by
  simpa only [project] using OmegaMatching.computes_project (replacement KleinOctantSATAxisCNFProjection.replacement) h
end CNF

namespace Permanent
open KleinOctantSATAxisExposedPrefix KleinOctantSATAxisRootCycles KleinOctantSATAxisNineTriangleClause
open ExactOnePermutationFormula ExactOnePermanentProjection
variable {n : ℕ}

def publicLeaf (p : Sites n × Axis) : Cell n ⊕ ℚ :=
  match p.1 with
  | .inl (.inl i) => ![.inr 1,substitution n i,.inr 0] p.2
  | .inl (.inr h) => .inr (helper h.2 p.2 : ℤ)
  | .inr (_,b) => .inr (if (if b then rightList p.2 else leftList p.2) then 1 else 0)

private theorem public_leaf (v : Sites n) (a : Axis) :
    OmegaMatching.leaf (publicLeaf (v,a)) =
      lists (weight (entry (fun i j => (X (i,j) : MvPolynomial (Cell n) ℚ)) ∘ (varIndex n).symm)) v a := by
  rcases v with (i|h)|⟨k,b⟩
  · fin_cases a <;> simp [publicLeaf,lists,weight,KleinOctantSATAxisIncidenceSum.vertex,OmegaMatching.leaf]
    unfold substitution
    rcases (varIndex n).symm i with t|c|s <;> simp [entry]
  · simp [publicLeaf,lists,weight,OmegaMatching.leaf]
  · dsimp only [publicLeaf,lists,Sum.elim_inr,OmegaMatching.leaf]
    split <;> simp

theorem paired_faces (n : ℕ) : Paired (faces (graph n)) := paired _ loopless

theorem project (n : ℕ) : bind₁ (OmegaMatching.leaf ∘ replacement publicLeaf)
    (polynomial (graph n))=Statement.perm ℚ n := by
  rw [specialize]
  simp only [public_leaf]
  exact KleinOctantSATAxisExposedPrefix.permanent (fun i j => X (i,j))

theorem size_transfer {n s : ℕ} (h : Statement.Computes (polynomial (graph n)) s) :
    Statement.Computes (Statement.perm ℚ n) s := by
  simpa only [project] using OmegaMatching.computes_project (replacement publicLeaf) h

theorem sizes (n : ℕ) : Fintype.card (Vertex (Sites n) (Edges n))=237*n^2+392*n+80 ∧
    Fintype.card (Row (Edges n))=432*n^2+720*n+144 := by
  obtain ⟨v,e⟩ := KleinOctantSATAxisExposedPrefix.resources n
  simp only [Vertex,Row,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,v,e]
  constructor <;> ring

end Permanent
end D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidProjection
