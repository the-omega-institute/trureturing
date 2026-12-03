# The determinant `Ψ`

## Abstract

The determinant `Ψ`

Four sites `a, b, c, d`; a word at a site is a pair (rows, columns) of tuples of natural numbers. `Ψ` is the determinant of a matrix over `ℤ[x]`, `y = x²`, with the blocks (rows `a, d | c, b`, columns `a, d | c, b`) `ad: C`, `cb: -(y-1)C`, `ac: Λ`, `ab: (y-1)ΛB`, `dc: BᵀΛ`, `db: -Λ`, and minus the transposes.

**Theorem 1.1 (dvd_det_sub).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cross/Psi.dvd_det_sub`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cross/Psi.dvd_det_sub` (`✓ std3`). ∎

*Citation.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

Congruent matrices have congruent determinants.

## References

- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cross/Psi.dvd_det_sub`
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cross/Meix](Meix.md)
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cross/Near](Near.md)
