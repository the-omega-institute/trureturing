# A diagonal projection for tripartite matchings

## Abstract

A diagonal projection for tripartite matchings

A variable survives the substitution exactly when the third coordinate agrees with the first. All coefficients and polynomial identities in the substitution work over every commutative semiring.

**Theorem 1.1 (project_matching_over).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.project_matching_over`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.project_matching_over` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

Summands with nonidentity third permutation acquire a zero factor. The remaining sum is the permanent over the original commutative semiring.

**Theorem 1.2 (permanent_lower_bound_over).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.permanent_lower_bound_over`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.permanent_lower_bound_over` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

Fix the threshold at a characteristic different from two before choosing the coefficient field. The exponent coefficient is 1/1600².

**Theorem 1.3 (rationalPermanentFixed).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.rationalPermanentFixed`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.rationalPermanentFixed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

In characteristic zero the bound at 1/1600² applies to the rational permanent.

**Theorem 1.4 (rationalPermanent).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.rationalPermanent`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.rationalPermanent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

The explicit coefficient witnesses an absolute positive real constant for the rational permanent bound.

**Theorem 1.5 (matching_lower_bound_over).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.matching_lower_bound_over`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.matching_lower_bound_over` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

The diagonal substitution preserves the gate budget and transfers the permanent inequality to tripartite matchings over every field outside characteristic two.

**Theorem 1.6 (computes_project).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.computes_project`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.computes_project` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

Replace each circuit input leaf by its chosen input or scalar. Addition and multiplication preserve the original dependency order.

**Theorem 1.7 (project_matching).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.project_matching`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.project_matching` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

Only the identity permutation survives in the third coordinate. Summing the remaining permutations gives the permanent.

**Theorem 1.8 (matching_lower_bound).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.matching_lower_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.matching_lower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

Apply size preservation to project a matching circuit onto the permanent.

## References

- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.computes_project`
- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.matching_lower_bound`
- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.matching_lower_bound_over`
- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.permanent_lower_bound_over`
- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.project_matching`
- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.project_matching_over`
- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.rationalPermanent`
- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.rationalPermanentFixed`
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Solution](../Solution.md)
