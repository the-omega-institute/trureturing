# Diagonal Cells

## Abstract

Equivariant diagonal cells and selection inside a subgroup.

Twisted translations preserve admissibility and transport the involution on diagonal cells. On H itself, invariant subsets have every admissible even size and have odd sizes exactly when there is an admissible fixed point.

**Definition 1.1 (diagonalCell).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/DiagonalCells.diagonalCell`

*Formalization.* `D5/S3/FiniteGroups/GeneralizedCayley/DiagonalCells.diagonalCell` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Intersect the right coset of x with its image under the involution and remove the forbidden points.

**Theorem 1.2 (diagonal_stable).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/DiagonalCells.diagonal_stable`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/DiagonalCells.diagonal_stable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G} (x : G), Stable (iota α) (diagonalCell α H x)

**Theorem 1.3 (twist_diagonal).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/DiagonalCells.twist_diagonal`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/DiagonalCells.twist_diagonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G} (h x : G), h ∈ H → twist α h '' diagonalCell α H x = diagonalCell α H (x * α h)

**Theorem 1.4 (diagonal_equiv).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/DiagonalCells.diagonal_equiv`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/DiagonalCells.diagonal_equiv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

∀ {G : Type u_1} [inst : Group G] {α : G ≃* G} (ha : Function.Involutive ⇑α) {H : Subgroup G} (hH : AlphaInvariant α H) (x y : G) (hy : y ∈ D H x), ∃ e, ∀ (z : ↑(diagonalCell α H x)), ↑(e z) = twist α (Classical.choose ⋯) ↑z ∧ ↑(e ⟨iota α ↑z, ⋯⟩) = iota α ↑(e z)

**Theorem 1.5 (select_internal).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/DiagonalCells.select_internal`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/DiagonalCells.select_internal` (`✓ std3`). ∎

*Citation.* Yasamin Khaefi, Fateme Sadat Seiedali (2026). *On subgroup perfect codes and regular sets in generalized Cayley graphs*. DOI: [10.48550/arXiv.2611.00893](https://doi.org/10.48550/arXiv.2611.00893). URL: <https://arxiv.org/abs/2611.00893v1>.

*Commentary.*

The internal criterion is the finite-group argument of Lemma 4.2 of Khaefi–Seiedali. ∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ [Fintype G] (a : ℕ), (∃ S ⊆ ↑H \ omega α, Stable (iota α) S ∧ S.ncard = a) ↔ a ≤ (↑H \ omega α).ncard ∧ (a % 2 = 0 ∨ Nonempty ↑((↑H).inter (Omega α)))

## References

- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/DiagonalCells.diagonalCell`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/DiagonalCells.diagonal_equiv`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/DiagonalCells.diagonal_stable`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/DiagonalCells.select_internal`
- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/DiagonalCells.twist_diagonal`
- Dependency: [D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra](CayleyAlgebra.md)
- Dependency: [D5/S3/FiniteGroups/GeneralizedCayley/StableBlock](StableBlock.md)
