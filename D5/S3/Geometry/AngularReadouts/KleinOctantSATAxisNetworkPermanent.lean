/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisNetworkPermanent
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisNetworkPermanent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A polynomial-size family of point-joined octant squares strictly projects its axis-weight polynomial onto the rational permanent. Every leaf becomes an original matrix variable or one of minus one, zero and one. The underlying subdivision graph is always bipartite and hence always feasible. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisIncidenceSum
import D5.S3.Combinatorics.AlgebraicComplexity.Matching.Projection

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisNetworkPermanent
set_option autoImplicit false

open Finset Equiv MvPolynomial KleinOctantSATSharedAxisFaces KleinOctantSATAxisChartJoins
open KleinOctantSATAxisIncidenceSum DiagonalSlotRooks ThreeLiteralRookClauses
open scoped Classical

theorem bipartite_feasible {n : ℕ} (g : Edges n) : Nonempty (Network (ends g)) := by
  apply Nonempty.intro
  refine coloring (ends g) ?_
  refine ⟨Sum.elim (fun _ => 0) (fun _ => 1),?_⟩
  intro e
  exact (by decide : (0:Axis)≠1)

abbrev Name (n : ℕ) := Sites (boardEdges n) × Axis
abbrev Cell (n : ℕ) := Fin n × Fin n

noncomputable def polynomial (n : ℕ) : MvPolynomial (Name n) ℚ :=
  partition (ends (boardEdges n)) (fun i a => X (i,a))

def replacement (n : ℕ) (p : Name n) : Cell n ⊕ ℚ :=
  match p.1 with
  | .inr _ => Sum.inr (helper p.2)
  | .inl i =>
    match p.2 with
    | 0 => Sum.inr 1
    | 1 => Sum.elim (fun k => .inl (finProdFinEquiv.symm k)) (fun _ => .inr (-1)) (finSumFinEquiv.symm i)
    | 2 => Sum.inr 0

private noncomputable def generic (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Cell n) ℚ) :=
  Matrix.of fun i j => X (i,j)

private theorem leaf (n : ℕ) (i : Sites (boardEdges n)) (a : Axis) :
    OmegaMatching.leaf (replacement n (i,a)) =
      weights (boardEdges n) (ThreeLiteralReverseProjection.substitution (generic n)) i a := by
  cases i with
  | inr e => fin_cases a <;> simp [replacement,weights,helper,OmegaMatching.leaf]
  | inl i =>
    obtain ⟨(k|k),rfl⟩ := finSumFinEquiv.surjective i <;> fin_cases a <;>
      simp only [replacement,OmegaMatching.leaf,weights,vertex,Sum.elim_inl,Sum.elim_inr,Equiv.symm_apply_apply,
        ThreeLiteralReverseProjection.substitution,ThreeLiteralReverseProjection.unflatten,generic,Matrix.of_apply] <;> simp

theorem project (n : ℕ) :
    bind₁ (OmegaMatching.leaf ∘ replacement n) (polynomial n)=Statement.perm ℚ n := by
  let g := boardEdges n
  let w := weights g (ThreeLiteralReverseProjection.substitution (generic n))
  have mapped : bind₁ (OmegaMatching.leaf ∘ replacement n) (polynomial n)=partition (ends g) w := by
    rw [polynomial,partition_eq,partition_eq,map_sum]
    apply sum_congr rfl
    intro a _
    dsimp only [w,g]
    by_cases ok : Proper (ends (boardEdges n)) a
    · simp only [ite_eq_left ok,map_prod,bind₁_X_right,Function.comp_apply,leaf]
    · simp only [ite_eq_right ok,map_zero]
  rw [mapped,stable,independent_permanent]
  rfl

theorem size_transfer {n s : ℕ} (h : Statement.Computes (polynomial n) s) :
    Statement.Computes (Statement.perm ℚ n) s := by
  simpa only [project] using OmegaMatching.computes_project (replacement n) h

theorem patch_count (n : ℕ) :
    Fintype.card (Sites (boardEdges n))+Fintype.card (Wires (boardEdges n)) ≤ 6*n^3+4*n^2+n := by
  simp only [Sites,Wires,Fintype.card_sum,Fintype.card_fin,Area,Fintype.card_coe,Fintype.card_prod,Fintype.card_bool]
  have h := board_edge_bound n
  nlinarith


end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisNetworkPermanent
