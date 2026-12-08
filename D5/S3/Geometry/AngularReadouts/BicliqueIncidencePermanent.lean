/- GID: D5/S3/Geometry/AngularReadouts/BicliqueIncidencePermanent
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BicliqueIncidencePermanent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The generic permanent is a projection of the residue-witness polynomial of always feasible bipartite incidence windows using only minus one, zero, one and individual matrix entries. -/
import D5.S3.Geometry.AngularReadouts.BicliqueIncidenceWeights
import D5.S3.Geometry.AngularReadouts.DiagonalSlotRooks
import D5.S3.Geometry.AngularReadouts.StarResiduePolynomial

namespace D5.S3.Geometry.AngularReadouts.BicliqueIncidencePermanent
open BicliqueIncidenceWeights BicliqueSupportWindows UnitBicliqueWindows DiagonalSlotRooks
open MvPolynomial ThreeLiteralRookClauses
set_option autoImplicit false
variable {m n k : ℕ} {R : Type} [CommRing R] [Algebra ℚ R]

def assignment (w : Fin m → R) : Vertex m n × Fin 9 → R
  | (.inl i,x) => leftWeight (w i) x
  | (.inr _,y) => rightWeight y

open scoped Classical in
theorem independent_sets (g : Edges m) (q : Fin n ≃ ↥g) (w : Fin m → R) :
    aeval (assignment w) (StarResiduePolynomial.polynomial (windows (labels (fun j => (q j).val)))) =
      ∑ a : {a : Fin m → Bool // independent g a}, ∏ i, if a.val i then w i else 1 := by
  let es (j : Fin n) := (q j).val
  have same (a : Fin m → Bool) : Independent es a ↔ independent g a := by
    constructor
    · intro h edge he
      simpa [es] using h (q.symm ⟨edge,he⟩)
    · exact fun h j => h (q j).val (q j).property
  simp only [StarResiduePolynomial.polynomial,map_sum,map_mul,map_prod,aeval_X,Fintype.prod_sum_type,assignment]
  rw [BicliqueIncidenceWeights.native es w]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight same) _ _ (fun _ => rfl)

theorem permanent (A : Matrix (Fin k) (Fin k) R) (q : Fin n ≃ ↥(boardEdges k)) :
    aeval (assignment (ThreeLiteralReverseProjection.substitution A))
      (StarResiduePolynomial.polynomial (windows (labels (fun j => (q j).val)))) = A.permanent := by
  rw [independent_sets,independent_permanent]

theorem generic_projection (q : Fin n ≃ ↥(boardEdges k)) :
    let A := Matrix.of (fun i j : Fin k => (X (i,j) : MvPolynomial _ ℚ))
    ∃ σ : Vertex (Area k+k) n × Fin 9 → MvPolynomial (Fin k × Fin k) ℚ,
      (∀ p, σ p=0 ∨ σ p=1 ∨ σ p= -1 ∨ ∃ ij, σ p=X ij) ∧
      aeval σ (StarResiduePolynomial.polynomial (windows (labels (fun j => (q j).val)))) = A.permanent := by
  dsimp only
  let A := Matrix.of (fun i j : Fin k => (X (i,j) : MvPolynomial _ ℚ))
  refine ⟨assignment (ThreeLiteralReverseProjection.substitution A),?_,permanent A q⟩
  rintro ⟨i|j,x⟩
  · simp only [assignment,leftWeight]
    split
    · exact Or.inr (Or.inl rfl)
    split
    · unfold ThreeLiteralReverseProjection.substitution
      cases finSumFinEquiv.symm i with
      | inl t => exact Or.inr (Or.inr (Or.inr ⟨finProdFinEquiv.symm t,rfl⟩))
      | inr t => exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl rfl
  · simp only [assignment,rightWeight]
    split
    · exact Or.inr (Or.inl rfl)
    split
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl rfl

theorem frames (q : Fin n ≃ ↥(boardEdges k)) :
    3*((GapStarEdges.spokes (edges (Area k+k) n)).map MixedStarGaps.ends).length ≤
      6*(k*k+k)*(2*k^3+k^2) := by
  have card := Fintype.card_congr q
  simp only [Fintype.card_fin,Fintype.card_coe] at card
  have bound : n ≤ 2*k^3+k^2 := card.trans_le (board_edge_bound k)
  have len {V : Type} (es : List (V × V)) : (GapStarEdges.spokes es).length=2*es.length := by
    induction es with
    | nil => rfl
    | cons e es ih => simp [GapStarEdges.spokes] at ih ⊢; omega
  simp [List.length_map,len,edges,Area]
  nlinarith [Nat.mul_le_mul_left (6*(k*k+k)) bound]

end D5.S3.Geometry.AngularReadouts.BicliqueIncidencePermanent
