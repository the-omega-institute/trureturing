# Section "Flat or contracting": transversal matrices

## Abstract

Section "Flat or contracting": transversal matrices

"We call W₁, W₂, … transversal if both their column spaces and their row spaces are independent." The theorem `transversal_iff` says that this holds if and only if, for some invertible p and q, W_k = p·dg(S_k)·q with disjoint sets S_k.

**Theorem 1.1 (transversal_iff).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Flag/Transversal.transversal_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Flag/Transversal.transversal_iff` (`✓ std3`). ∎

*Citation.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

Matrices are transversal if and only if in some frame (p, q) they are diagonal, with entries 0 and 1 and with disjoint supports.

## References

- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Flag/Transversal.transversal_iff`
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Nc/Flag/Para](Para.md)
