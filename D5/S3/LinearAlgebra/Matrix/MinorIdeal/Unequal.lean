/- GID: D5/S3/LinearAlgebra/Matrix/MinorIdeal/Unequal
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/MinorIdeal/Unequal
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
/-- If `f` selects a different number of rows from the first block than `g` selects columns from
it, then the minor `det ((fromBlocks A₁ 0 0 A₂).submatrix f g)` vanishes. -/
theorem minorIdeal_fromBlocks_le_neCase {R : Type*} [CommRing R] {l₁ o₁ l₂ o₂ : Type*}
    (A₁ : Matrix l₁ o₁ R) (A₂ : Matrix l₂ o₂ R) (r : ℕ)
    (f : Fin r → l₁ ⊕ l₂) (g : Fin r → o₁ ⊕ o₂)
    (hne : Fintype.card {i // (f i).isLeft} ≠ Fintype.card {j // (g j).isLeft}) :
    ((Matrix.fromBlocks A₁ 0 0 A₂).submatrix f g).det = 0 := by
  classical
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hprod : ∏ i, ((Matrix.fromBlocks A₁ 0 0 A₂).submatrix f g) (σ i) i = 0 := by
    by_contra hcontra
    have hall : ∀ i, (f (σ i)).isLeft = (g i).isLeft := by
      intro i
      by_contra hi
      apply hcontra
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp only [Matrix.submatrix_apply]
      rcases hfi : f (σ i) with p | p <;> rcases hgi : g i with q | q <;>
        simp_all [Matrix.fromBlocks]
    have heq : {i // (g i).isLeft} ≃ {i // (f i).isLeft} :=
      Equiv.subtypeEquiv σ (fun i => by rw [hall i])
    exact hne (Fintype.card_congr heq).symm
  rw [hprod, smul_zero]


end D5.S3.LinearAlgebra.Matrix.MinorIdeal
