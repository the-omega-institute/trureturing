# Norms of loads

## Abstract

Norms of loads

For the proof of Theorem thm:laws (`Paper/Laws.lean`): the norms ‖n‖² = Σ n_e²/α e of loads, and, if Σ_e α e·w(e)² ≤ Σ_ν β ν·w(ν)², a new load of norm ≤ (1+η)·S·R that costs at least as much as S times an old load of norm ≤ R.

**Theorem 1.1 (exists_load).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Price/Norm.exists_load`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Price/Norm.exists_load` (`✓ std3`). ∎

*Citation.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

One price: if Σα·w² ≤ Σβ·w′² and ‖n‖ ≤ R, then for S large (S·η·R ≥ ‖1‖) there is a natural load x with ‖x‖ ≤ (1+η)·S·R and Σ S·n·w ≤ Σ x·w′.

## References

- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Price/Norm.exists_load`
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Nc/Price/LawF](LawF.md)
