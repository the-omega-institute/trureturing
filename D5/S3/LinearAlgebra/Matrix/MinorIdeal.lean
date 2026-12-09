/- GID: D5/S3/LinearAlgebra/Matrix/MinorIdeal
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/MinorIdeal
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The minor ideals of a block diagonal matrix satisfy the antidiagonal product convolution. -/

module

public import D5.S3.LinearAlgebra.Matrix.MinorIdeal.Balanced
public import D5.S3.LinearAlgebra.Matrix.MinorIdeal.Unequal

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
/-- The numbers of indices of `Fin r` sent into the left and right summand add up to `r`. -/
private theorem card_isLeft_add_card_not_isLeft {α β : Type*} {r : ℕ} (h : Fin r → α ⊕ β) :
    Fintype.card {i // (h i).isLeft} + Fintype.card {i // ¬ (h i).isLeft} = r := by
  classical
  rw [← Fintype.card_sum]
  exact (Fintype.card_congr (Equiv.sumCompl (fun i => (h i).isLeft))).trans (Fintype.card_fin r)

/-- For the block diagonal matrix `fromBlocks A₁ 0 0 A₂`,
`I_r(fromBlocks A₁ 0 0 A₂) ⊆ ∑_{r₁ + r₂ = r} I_{r₁}(A₁) · I_{r₂}(A₂)`. -/
theorem minorIdeal_fromBlocks_le {R : Type*} [CommRing R] {l₁ o₁ l₂ o₂ : Type*}
    (A₁ : Matrix l₁ o₁ R) (A₂ : Matrix l₂ o₂ R) (r : ℕ) :
    minorIdeal (Matrix.fromBlocks A₁ 0 0 A₂) r
      ≤ ∑ p ∈ Finset.antidiagonal r, minorIdeal A₁ p.1 * minorIdeal A₂ p.2 := by
  classical
  rw [minorIdeal, Ideal.span_le]
  rintro x ⟨f, g, rfl⟩
  have hsumf := card_isLeft_add_card_not_isLeft f
  by_cases heq : Fintype.card {i // (f i).isLeft} = Fintype.card {j // (g j).isLeft}
  · exact minorIdeal_mem_antidiagonal_sum A₁ A₂ r _ _ hsumf _
      (minorIdeal_fromBlocks_le_eqCase A₁ A₂ r f g heq)
  · rw [minorIdeal_fromBlocks_le_neCase A₁ A₂ r f g heq]
    exact Submodule.zero_mem _

/-- **Stacks 07Z7** (part 4).
For the block diagonal matrix `diag(A₁, A₂) = fromBlocks A₁ 0 0 A₂`,
`I_r(diag(A₁, A₂)) = ∑_{r₁ + r₂ = r} I_{r₁}(A₁) · I_{r₂}(A₂)`, where the sum runs over all pairs
`(r₁, r₂)` of natural numbers with `r₁ + r₂ = r`. -/
@[stacks 07Z7 "(4)"]
theorem minorIdeal_fromBlocks {R : Type*} [CommRing R] {l₁ o₁ l₂ o₂ : Type*}
    (A₁ : Matrix l₁ o₁ R) (A₂ : Matrix l₂ o₂ R) (r : ℕ) :
    minorIdeal (Matrix.fromBlocks A₁ 0 0 A₂) r =
      ∑ p ∈ Finset.antidiagonal r, minorIdeal A₁ p.1 * minorIdeal A₂ p.2 :=
  le_antisymm (minorIdeal_fromBlocks_le A₁ A₂ r) (minorIdeal_fromBlocks_ge A₁ A₂ r)

end D5.S3.LinearAlgebra.Matrix.MinorIdeal
