/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/WeightedBoundary/Q9WeightedBoundaryTotal
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/WeightedBoundary/Q9WeightedBoundaryTotal
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Archive.Sensitivity]
   utility: none
   digest: Weighted exterior determinant factorization at total order 258. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9WeightedBoundaryGram

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.WeightedBoundary.Q9WeightedBoundaryTotal

open scoped BigOperators Matrix
open D5.S3.Combinatorics.Graph.Hypercube
open BalancedCriticalSpectrum (Q IsBalanced flip)
open Q9BoundaryGram (Interior Exterior)
open Q9IsotropicHuang (flipSign)
open Q9WeightedBoundaryGram (RootedRows rowVertex rootedBiadjacency switched gram_split)

open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private regular_parity_card interior_card cube_opposite_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9BoundaryGram
open private rooted_parity rooted_card interiorUnion balanced_switch balanced_union unsigned_zero from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9WeightedBoundaryGram

variable {R : Type*} [CommRing R]

-- The two dependent reindexings of the interior and exterior elaborate together here.
set_option maxHeartbeats 950000 in
open Classical in
/-- The square factor is the switched weighted boundary on the actual exterior.
Its Gram is block diagonal and its determinant squared is the product of the
two rooted defects. Coordinate weights can be specialized in any commutative ring. -/
theorem separated_cubic_weighted_boundary_factorization_of_card_add
    (C D : Finset (Q 9)) (b : Bool)
    (hcard : C.card + D.card = 258) (hdisj : Disjoint C D)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, ¬ (hypercube 9).Adj x y)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    (hbC : IsBalanced C) (hbD : IsBalanced D)
    (c : (C : Set (Q 9))) (d : (D : Set (Q 9)))
    (hc : cubeParity c.1 = b) (hd : cubeParity d.1 = b) :
    let Rows := RootedRows C b c ⊕ RootedRows D b d
    ∃ (s : Q 9 → ℤ) (e : Rows ≃ Exterior (C ∪ D) b),
      (∀ x, s x * s x = 1) ∧ Fintype.card Rows = 127 ∧ ∀ w : Fin 9 → R,
      let q := ∑ a, w a ^ 2
      let M_C := rootedBiadjacency w C b c
      let M_D := rootedBiadjacency w D b d
      let B_C := q • 1 - M_C * M_Cᵀ
      let B_D := q • 1 - M_D * M_Dᵀ
      let Z : Matrix Rows Rows R := fun i j =>
        let x := rowVertex i
        let y := (e j).1.1
        (s x : R) * (∑ a, if flip x a = y then w a * (flipSign a x : R) else 0) * (s y : R)
      Z * Zᵀ = Matrix.fromBlocks B_C 0 0 B_D ∧ B_C.det * B_D.det = Z.det ^ 2 := by
  classical
  dsimp only
  let Rows := RootedRows C b c ⊕ RootedRows D b d
  let r : Rows ↪ Q 9 := ⟨rowVertex, by
    intro i j hij
    cases i with
    | inl x =>
      cases j with
      | inl y => exact congrArg Sum.inl (Subtype.ext (Subtype.ext hij))
      | inr y => exact (Finset.disjoint_left.mp hdisj x.1.property
          ((show x.1.1 = y.1.1 from hij) ▸ y.1.property)).elim
    | inr x =>
      cases j with
      | inl y => exact (Finset.disjoint_left.mp hdisj y.1.property
          ((show x.1.1 = y.1.1 from hij) ▸ x.1.property)).elim
      | inr y => exact congrArg Sum.inr (Subtype.ext (Subtype.ext hij))⟩
  have hr (i : Rows) : cubeParity (r i) = b := by
    cases i with
    | inl x => exact rooted_parity x
    | inr x => exact rooted_parity x
  have hrows : Fintype.card Rows = 127 := by
    have hrc := rooted_card C b c hc hrC
    have hrd := rooted_card D b d hd hrD
    rw [Fintype.card_sum]
    omega
  let f := interiorUnion b hdisj
  have hout : Fintype.card (Exterior (C ∪ D) b) = 127 := by
    have hpc := regular_parity_card C (!b) (d := 3) (by decide) hrC
    have hpd := regular_parity_card D (!b) (d := 3) (by decide) hrD
    have hcomp := Fintype.card_subtype_compl
      (fun y : {x : Q 9 // cubeParity x ≠ b} => y.1 ∈ C ∪ D)
    change Fintype.card (Exterior (C ∪ D) b) =
      Fintype.card {x : Q 9 // cubeParity x ≠ b} - Fintype.card (Interior (C ∪ D) b) at hcomp
    rw [hcomp, cube_opposite_card, ← Fintype.card_congr f, Fintype.card_sum,
      interior_card, interior_card]
    omega
  let e : Rows ≃ Exterior (C ∪ D) b := Fintype.equivOfCardEq (hrows.trans hout.symm)
  obtain ⟨s, hs, hswitch⟩ := balanced_switch (R := R) (C ∪ D)
    (balanced_union hdisj hsep hbC hbD)
  refine ⟨s, e, hs, hrows, fun w => ?_⟩
  let H := switched w s
  let K := H.submatrix r (fun y : Exterior (C ∪ D) b => y.1.1)
  let M := H.submatrix r (fun y : Interior (C ∪ D) b => y.1.1)
  let Z := K.submatrix id e
  let q := ∑ a, w a ^ 2
  let M_C := rootedBiadjacency w C b c
  let M_D := rootedBiadjacency w D b d
  let B_C := q • 1 - M_C * M_Cᵀ
  let B_D := q • 1 - M_D * M_Dᵀ
  change Z * Zᵀ = Matrix.fromBlocks B_C 0 0 B_D ∧ B_C.det * B_D.det = Z.det ^ 2
  have hM : M.submatrix id f = Matrix.fromBlocks M_C 0 0 M_D := by
    ext (i | i) (j | j)
    · exact hswitch w _ (Finset.mem_union_left _ i.1.property)
        _ (Finset.mem_union_left _ j.property)
    · exact (hswitch w _ (Finset.mem_union_left _ i.1.property)
        _ (Finset.mem_union_right _ j.property)).trans
        (unsigned_zero w (hsep _ i.1.property _ j.property))
    · exact (hswitch w _ (Finset.mem_union_right _ i.1.property)
        _ (Finset.mem_union_left _ j.property)).trans
        (unsigned_zero w fun ha => hsep _ j.property _ i.1.property ha.symm)
    · exact hswitch w _ (Finset.mem_union_right _ i.1.property)
        _ (Finset.mem_union_right _ j.property)
  have hblock : Z * Zᵀ = Matrix.fromBlocks B_C 0 0 B_D := by
    rw [show Z * Zᵀ = K * Kᵀ from Matrix.submatrix_mul_transpose_submatrix e K]
    have hGram : K * Kᵀ = q • 1 - M * Mᵀ := gram_split w s hs (C ∪ D) b r hr
    have hreindex : M.submatrix id f * (M.submatrix id f)ᵀ = M * Mᵀ := by
      rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
    have hprod : M * Mᵀ = Matrix.fromBlocks (M_C * M_Cᵀ) 0 0 (M_D * M_Dᵀ) := by
      calc
        _ = M.submatrix id f * (M.submatrix id f)ᵀ := hreindex.symm
        _ = _ := by
          rw [hM, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
          simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [hGram, hprod]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply, B_C, B_D]
  refine ⟨hblock, ?_⟩
  rw [← Matrix.det_fromBlocks_zero₂₁ B_C 0 B_D, ← hblock, Matrix.det_mul, Matrix.det_transpose,
    pow_two]

#print axioms separated_cubic_weighted_boundary_factorization_of_card_add

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.WeightedBoundary.Q9WeightedBoundaryTotal
