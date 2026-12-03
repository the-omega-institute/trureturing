# Section "Flat or contracting", step "Rank one": vectors and matrices of rank one

## Abstract

Section "Flat or contracting", step "Rank one": vectors and matrices of rank one

**Theorem 1.1 (row_ne_zero).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Flag/Exchange.row_ne_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Flag/Exchange.row_ne_zero` (`✓ std3`). ∎

*Citation.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

Linear algebra over F₂ for the proof of Theorem thm:alt (Paper/Alternative.lean). The matrix u xᵀ is `vecMulVec u x`. For nonzero u₁x₁ᵀ and u₂x₂ᵀ, the matrices W, u₁x₁ᵀ, u₂x₂ᵀ are transversal if and only if u₁, u₂ are independent modulo the column space of W, and x₁, x₂ modulo its row space (`transversal_vec_iff`). The lemma `connect` joins any two vectors outside a subspace of codimension at least 2 by steps x ↦ x + y with x, y independent modulo the subspace.

## References

- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Flag/Exchange.row_ne_zero`
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Nc/Flag/Transversal](Transversal.md)
