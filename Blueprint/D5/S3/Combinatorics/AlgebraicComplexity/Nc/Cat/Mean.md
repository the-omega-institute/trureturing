# Means over large windows

## Abstract

Means over large windows

**Theorem 1.1 (nm_shift).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cat/Mean.nm_shift`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cat/Mean.nm_shift` (`✓ std3`). ∎

*Citation.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

Windows: two sheets (`Bool`), `0 ≤ i < n²`, `0 ≤ k < n`. `mean f` is the limit (along an ultrafilter) of the means of `f n` over the `n`-th window: a positive linear functional on bounded functions, invariant under translations, with the inequality of Cauchy and Schwarz.

## References

- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cat/Mean.nm_shift`
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cat/Core](Core.md)
