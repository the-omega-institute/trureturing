# Sums over two families of bits as permanents

## Abstract

Sums over two families of bits as permanents

**Theorem 1.1 (gridMatrix_permanent).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Nc/PermGrid.gridMatrix_permanent`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Nc/PermGrid.gridMatrix_permanent` (`✓ std3`). ∎

*Citation.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

`N` is a finite set of incidences with two permutations `σ`, `ρ`. A bit for every orbit of `σ` and a bit for every orbit of `ρ` are summed over, and every incidence contributes a weight that depends on its two bits. The sum is a permanent of size `3 * |N|`.

## References

- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Nc/PermGrid.gridMatrix_permanent`
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Nc/PermCoeff](PermCoeff.md)
