/- GID: D5/S3/LinearAlgebra/Matrix/MinorIdeal/Balanced
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/MinorIdeal/Balanced
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The minor ideals of a block diagonal matrix satisfy the antidiagonal product convolution. -/

module

public import D5.S3.LinearAlgebra.Matrix.MinorIdeal.Basic

/-!
# Minor ideals of block diagonal matrices

Modified from AxiomMath/Stacks, revision 0fda22615cc667db43a1f335ab21abba659c976e,
`StacksFrontier/LinearAlgebra/Matrix/MinorIdeal.lean`, definition and block-law proof closure.
Source SHA-256: f4f4f7059f20d78d3cee022cb06f52cf6caff842aae0dc740d03df894e94f0ae.
This is a modified Apache-2.0 source: only the block-law closure is retained, and imports expose
only the APIs used by this closure. Source module visibility is preserved. The redundant complementary-count premise
in the balanced helper is supplied by the pinned complement-cardinality theorem.
The three entry/selection identities assume only a zero element, as their source proofs permit. Declaration elaboration is synchronous,
and the live closure is partitioned into dependency modules in the canonical project namespace. The complete
upstream license and provenance are in `Library/LinearAlgebra/axiommath2026minorideals.md`.
No upstream file-level copyright notice was present in the source.

The source belongs to StacksFrontier (AI-authored), not the human-reviewed Stacks Core.
Stacks Project Tag 07Z7(4) supplies the mathematical reference; its prose is not licensed
here as Apache-2.0. All selections are arbitrary maps from `Fin r`; the ambient row and
column types need not be finite or inhabited. Only a commutative ring is assumed.

Retirement criterion: when this repository's pinned Mathlib contains an equivalent
minor-ideal definition and the full arbitrary-ring/all-index/all-r block equality,
replace this transplant and its callers by direct applications of those pinned APIs.
-/

@[expose] public section

set_option Elab.async false

namespace D5.S3.LinearAlgebra.Matrix.MinorIdeal
/-- If `f` selects as many rows from the first block as `g` selects columns from it, and hence for the second block, then the minor `det ((fromBlocks A₁ 0 0 A₂).submatrix f g)` lies in
`I_{n₁}(A₁) · I_{n₂}(A₂)`, where `n₁` and `n₂` are the numbers of rows selected from the two
blocks. -/
theorem minorIdeal_fromBlocks_le_eqCase {R : Type*} [CommRing R] {l₁ o₁ l₂ o₂ : Type*}
    (A₁ : Matrix l₁ o₁ R) (A₂ : Matrix l₂ o₂ R) (r : ℕ)
    (f : Fin r → l₁ ⊕ l₂) (g : Fin r → o₁ ⊕ o₂)
    (hcard : Fintype.card {i // (f i).isLeft} = Fintype.card {j // (g j).isLeft}) :
    ((Matrix.fromBlocks A₁ 0 0 A₂).submatrix f g).det
      ∈ minorIdeal A₁ (Fintype.card {i // (f i).isLeft})
        * minorIdeal A₂ (Fintype.card {i // ¬(f i).isLeft}) := by
  classical
  have hcard2 := Fintype.card_compl_eq_card_compl
    (fun i => (f i).isLeft) (fun j => (g j).isLeft) hcard
  set n₁ := Fintype.card {i // (f i).isLeft}
  set n₂ := Fintype.card {i // ¬(f i).isLeft}
  set M : Matrix (Fin r) (Fin r) R := (Matrix.fromBlocks A₁ 0 0 A₂).submatrix f g with hM
  set eR : Fin r ≃ {i // (f i).isLeft} ⊕ {i // ¬ (f i).isLeft} :=
    (Equiv.sumCompl (fun i => (f i).isLeft)).symm with heR
  set eC : Fin r ≃ {j // (g j).isLeft} ⊕ {j // ¬ (g j).isLeft} :=
    (Equiv.sumCompl (fun j => (g j).isLeft)).symm
  let wL : {j // (g j).isLeft} ≃ {i // (f i).isLeft} := (Fintype.equivOfCardEq hcard.symm)
  let wR : {j // ¬(g j).isLeft} ≃ {i // ¬(f i).isLeft} := (Fintype.equivOfCardEq hcard2.symm)
  set eC'' : Fin r ≃ {i // (f i).isLeft} ⊕ {i // ¬ (f i).isLeft} :=
    eC.trans (Equiv.sumCongr wL wR) with heC''
  set N : Matrix ({i // (f i).isLeft} ⊕ {i // ¬ (f i).isLeft})
      ({i // (f i).isLeft} ⊕ {i // ¬ (f i).isLeft}) R := M.submatrix eR.symm eC''.symm with hN
  set ρ : Equiv.Perm ({i // (f i).isLeft} ⊕ {i // ¬ (f i).isLeft}) := eC''.symm.trans eR with hρ
  have hdetN : N.det = (↑(Equiv.Perm.sign ρ) : R) * M.det := by
    have e1 : N = (M.submatrix eR.symm eR.symm).submatrix id ρ := by
      rw [hN]
      ext a b
      simp only [Matrix.submatrix_apply, id_eq, hρ, Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [e1, Matrix.det_permute', Matrix.det_submatrix_equiv_self]
  have heR_inl : ∀ a : {i // (f i).isLeft}, eR.symm (Sum.inl a) = (a : Fin r) :=
    fun a => by simp [heR, Equiv.sumCompl]
  have heR_inr : ∀ a : {i // ¬(f i).isLeft}, eR.symm (Sum.inr a) = (a : Fin r) :=
    fun a => by simp [heR, Equiv.sumCompl]
  have heC''_inl : ∀ a : {i // (f i).isLeft},
      eC''.symm (Sum.inl a) = ((wL.symm a : {j // (g j).isLeft}) : Fin r) :=
    fun a => by simp [heC'', Equiv.sumCompl, eC]
  have heC''_inr : ∀ a : {i // ¬(f i).isLeft},
      eC''.symm (Sum.inr a) = ((wR.symm a : {j // ¬(g j).isLeft}) : Fin r) :=
    fun a => by simp [heC'', Equiv.sumCompl, eC]
  have hmem : N.det ∈ minorIdeal A₁ n₁ * minorIdeal A₂ n₂ := by
    rw [hN, hM, Matrix.submatrix_submatrix]
    exact det_fromBlocks_submatrix_mem_mul A₁ A₂ _ _
      (fun a => by simpa [heR_inl] using a.property) (fun a => by simpa [heR_inr] using a.property)
      (fun a => by simpa [heC''_inl] using (wL.symm a).property)
      (fun a => by simpa [heC''_inr] using (wR.symm a).property)
  have hMdet : M.det = (↑(Equiv.Perm.sign ρ) : R) * N.det := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with h | h <;> simp [hdetN, h]
  rw [hMdet]
  exact Ideal.mul_mem_left _ _ hmem


end D5.S3.LinearAlgebra.Matrix.MinorIdeal
