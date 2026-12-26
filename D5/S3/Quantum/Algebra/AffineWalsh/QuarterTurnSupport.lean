/- GID: D5/S3/Quantum/Algebra/AffineWalsh/QuarterTurnSupport
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/QuarterTurnSupport
   mirror-E: none(waiver:exact-walsh-support-invariance)
   anchors: []
   utility: none
   digest: Full Walsh support is necessary for the signed quarter-turn to generate the rational cell algebra. -/

import D5.S3.Quantum.Algebra.AffineWalsh.RationalExtension

/-!
# The necessary support of the Walsh quarter-turn

A zero coordinate of the selected Walsh vector supplies a proper invariant
subspace containing every Walsh vector nonconstant on that axis. The original
affine generators and the specified quarter-turn preserve it.
-/

namespace D5.S3.Quantum.Algebra.AffineWalsh

open Matrix
set_option autoImplicit false

private def axisInvariant (axis : Cell → Fin 4) : Subalgebra ℚ CellMatrix where
  carrier := {A | ∀ s t, axis s = 0 → axis t ≠ 0 → A s t = 0}
  add_mem' hA hB s t hs ht := by simp [hA s t hs ht, hB s t hs ht]
  mul_mem' hA hB s t hs ht := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases mid : axis j = 0
    · simp [hB j t mid ht]
    · simp [hA s j hs mid]
  algebraMap_mem' r s t hs ht := by
    have ne : s ≠ t := fun e => ht (e ▸ hs)
    rw [Algebra.algebraMap_eq_smul_one]
    simp [ne]

private theorem missing_axis_proper (axis : Cell → Fin 4) (h : Cell)
    (respects : ∀ {s t}, SupportIncluded s t → axis s = 0 → axis t = 0)
    (origin : axis (0, 0, 0) = 0) (nonzero : axis (1, 1, 1) ≠ 0) (missing : axis h = 0) :
    Algebra.adjoin ℚ (insert (quarterTurn h) walshGenerators) ≠ ⊤ := by
  have included : insert (quarterTurn h) walshGenerators ⊆ axisInvariant axis := by
    rintro A (rfl | generator)
    · intro s t hs ht
      have fixed : (Equiv.swap ((0, 0, 0) : Cell) h) t = t :=
        Equiv.swap_apply_of_ne_of_ne (fun e => ht (e.symm ▸ origin))
          (fun e => ht (e.symm ▸ missing))
      have noSwap : (Equiv.swap ((0, 0, 0) : Cell) h) s ≠ t := fun e =>
        ht (((Equiv.swap ((0, 0, 0) : Cell) h).injective (e.trans fixed.symm)) ▸ hs)
      simp only [quarterTurn, Matrix.diagonal_mul, PEquiv.toMatrix_toPEquiv_eq,
        Matrix.submatrix_apply, Matrix.one_apply, id_eq]
      split_ifs with e
      · exact (noSwap e).elim
      · simp
    · intro s t hs ht
      have supported := walsh_algebra_support (Algebra.subset_adjoin generator)
      exact supported s t (fun support => ht (respects support hs))
  intro eq
  have atTop : (⊤ : Subalgebra ℚ CellMatrix) ≤ axisInvariant axis :=
    eq ▸ Algebra.adjoin_le included
  have forbidden := atTop (show Matrix.single ((0, 0, 0) : Cell) (1, 1, 1) (1 : ℚ) ∈
    (⊤ : Subalgebra ℚ CellMatrix) from Algebra.mem_top)
  have zero := forbidden (0, 0, 0) (1, 1, 1) origin nonzero
  simp at zero

private theorem walsh_adjoin_full_support (h : Cell)
    (generates : Algebra.adjoin ℚ (insert (quarterTurn h) walshGenerators) = ⊤) : FullSupport h := by
  refine ⟨fun hx => ?_, fun hy => ?_, fun hz => ?_⟩
  · exact missing_axis_proper Prod.fst h (fun support => support.1) rfl (by decide) hx generates
  · exact missing_axis_proper (fun x => x.2.1) h (fun support => support.2.1) rfl
      (by decide) hy generates
  · exact missing_axis_proper (fun x => x.2.2) h (fun support => support.2.2) rfl
      (by decide) hz generates

/-- If the specified quarter-turn generates all rational matrices with the affine operators,
then each factor of its selected Walsh vector is nonconstant. -/
theorem rational_quarter_turn_requires_full_support (h : Cell) (R : CellMatrix)
    (hWalsh : walshBasisMatrixᵀ * R * walshBasisMatrix = quarterTurn h)
    (generates : Algebra.adjoin ℚ (insert R forwardGenerators) = ⊤) : FullSupport h := by
  have hQuarter : walshCoordinates R = quarterTurn h := by
    rw [walshBasis_symmetric] at hWalsh
    exact hWalsh
  have image : (Algebra.adjoin ℚ (insert R forwardGenerators)).map walshCoordinates.toAlgHom =
      Algebra.adjoin ℚ (insert (quarterTurn h) walshGenerators) := by
    rw [AlgHom.map_adjoin, Set.image_insert_eq]
    change Algebra.adjoin ℚ (insert (walshCoordinates R) (walshCoordinates '' forwardGenerators)) = _
    rw [hQuarter, forwardGenerators_in_walsh]
  apply walsh_adjoin_full_support h
  rw [← image, generates]
  apply top_unique
  intro y _
  obtain ⟨z, rfl⟩ := walshCoordinates.surjective y
  exact ⟨z, Algebra.mem_top, rfl⟩

end D5.S3.Quantum.Algebra.AffineWalsh
