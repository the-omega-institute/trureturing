/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Lattice/HallTreeSurjection
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Hall Tree Surjection for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Lattice.RootedTreeFlow

set_option autoImplicit false
open Finset SimpleGraph MatrixTransportation MatrixEhrhartZeta
open scoped Classical

namespace ThawinrakSquarefree

variable {C R : Type*} [Fintype C] [Fintype R] (q : C → R → Prop)
variable [LinearOrder (Edge (augmented q))]

private abbrev embeddingTarget {A B : Type*} (_ : A ↪ B) := B

abbrev SquarefreeTrees := embeddingTarget (hallEmbeddingSquarefreeTrees q)

theorem squarefreeTrees_degree (T : SquarefreeTrees q) (u : C ⊕ R) :
    (incidentEdges T.1.1 u).card ≤ 2 := by
  convert T.2 u using 1
  congr 1
  ext e
  simp [incidentEdges]

/-- A squarefree admissible tree supplies original Hall demands via the
positive flow and the left leaf counts at the nonroot right vertices. -/
noncomputable def treeHall (T : SquarefreeTrees q) : HallDemands q :=
  ⟨leafChildren T.1.1,
    hall_of_feasible q _ (treeFlow T.1.2.choose) (treeFlow_feasible T.1.2.choose (squarefreeTrees_degree q T))⟩

/-- The retained embedding reaches every squarefree admissible tree. -/
theorem hallEmbedding_right_inv (T : SquarefreeTrees q) :
    hallEmbeddingSquarefreeTrees q (treeHall q T) = T := by
  let x := treeHall q T
  let f := (exists_minimum_admissible q x).choose
  let g := treeFlow T.1.2.choose
  have hf := (exists_minimum_admissible q x).choose_spec.1
  have hg : IsMinimum (fun _ => scale R) (columns (C := C) x.1) g :=
    (minimum_iff_cycleTest T.1.2.choose (treeFlow_feasible T.1.2.choose (squarefreeTrees_degree q T))
      (treeFlow_support T.1.2.choose (squarefreeTrees_degree q T))).mpr T.1.2.choose_spec
  have heq : f = g := hf.unique hg
  have hs : MatrixTransportation.support f = graph T.1.1 :=
    (congrArg MatrixTransportation.support heq).trans (treeFlow_support T.1.2.choose (squarefreeTrees_degree q T))
  apply Subtype.ext
  apply Subtype.ext
  funext e
  change (0 < f e) = T.1.1 e
  rw [← support_adj_edge, hs, graph_adj_edge]

theorem hallEmbedding_surjective : Function.Surjective (hallEmbeddingSquarefreeTrees q) :=
  fun T => ⟨treeHall q T, hallEmbedding_right_inv q T⟩

/-- Left inversion uses the unique recovery already proved by the embedding. -/
noncomputable def hallEquivSquarefreeTrees : HallDemands q ≃ SquarefreeTrees q where
  toFun := hallEmbeddingSquarefreeTrees q
  invFun := treeHall q
  left_inv x := (hallEmbeddingSquarefreeTrees q).injective
    (hallEmbedding_right_inv q (hallEmbeddingSquarefreeTrees q x))
  right_inv := hallEmbedding_right_inv q

end ThawinrakSquarefree

