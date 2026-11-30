# A diagonal projection for tripartite matchings

## Abstract

A diagonal projection for tripartite matchings

The substitution retains the triples whose last coordinate equals the first and sets every other variable to zero.

**Theorem 1.1 (computes_project).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.computes_project`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.computes_project` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

Replace each circuit input leaf by its chosen input or scalar. Addition and multiplication preserve the original dependency order.

**Theorem 1.2 (project_matching).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.project_matching`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.project_matching` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

Only the identity permutation survives in the third coordinate. Summing the remaining permutations gives the permanent.

**Theorem 1.3 (matching_lower_bound).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.matching_lower_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.matching_lower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

Apply size preservation to project a matching circuit onto the permanent.

## References

- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.computes_project`
- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.matching_lower_bound`
- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.project_matching`
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Matching/Permanent](Permanent.md)
