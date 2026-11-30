# One selected triple in every coordinate fiber

## Abstract

One selected triple in every coordinate fiber

Count the selected triples in each coordinate fiber. Cardinality one in every fiber characterizes the Boolean masks for tripartite matchings.

**Theorem 1.1 (quota_eq_mask_over).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Quotas.quota_eq_mask_over`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Quotas.quota_eq_mask_over` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

The equality uses only reindexing of the finite sum and holds over every commutative semiring.

**Theorem 1.2 (quota_lower_bound_over).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Quotas.quota_lower_bound_over`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Quotas.quota_lower_bound_over` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

For every zero or prime characteristic other than two, a single threshold works for every field of that characteristic. A circuit for the quota polynomial then has more than m^(log₂(m)^(1/3)/1600²) gates.

**Theorem 1.3 (permanent_matching_quota_bounds).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Quotas.permanent_matching_quota_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Quotas.permanent_matching_quota_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

A single characteristic-dependent threshold bounds the gate count for the permanent and all four matching-polynomial descriptions simultaneously.

**Theorem 1.4 (quota_lower_bound_fixed).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Quotas.quota_lower_bound_fixed`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Quotas.quota_lower_bound_fixed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

The rational quota polynomial satisfies the strict gate bound at coefficient 1/1600².

**Theorem 1.5 (quotas_iff).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Quotas.quotas_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Quotas.quotas_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

The three cardinality-one conditions are exactly the three unique-choice conditions.

**Theorem 1.6 (quota_eq_mask).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Quotas.quota_eq_mask`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Quotas.quota_eq_mask` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

Reindex the sum over selectors using equivalence of the two validity predicates.

**Theorem 1.7 (quota_lower_bound).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Quotas.quota_lower_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Quotas.quota_lower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

For sufficiently large orders the quota polynomial obeys the same gate lower bound as the rational permanent.

## References

- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Quotas.permanent_matching_quota_bounds`
- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Quotas.quota_eq_mask`
- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Quotas.quota_eq_mask_over`
- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Quotas.quota_lower_bound`
- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Quotas.quota_lower_bound_fixed`
- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Quotas.quota_lower_bound_over`
- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Quotas.quotas_iff`
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Matching/Masks](Masks.md)
