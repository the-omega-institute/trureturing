# Boolean masks for covers

## Abstract

Boolean masks for covers

A Boolean mask records every selected triple in a cover. Choosing the unique entry of each row recovers the cover and its monomial.

**Theorem 1.1 (mask_eq_cover_over).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Masks.mask_eq_cover_over`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Masks.mask_eq_cover_over` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

In each row, the product of Boolean-selected factors is the unique selected variable over any commutative semiring.

**Theorem 1.2 (mask_lower_bound_over).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Masks.mask_lower_bound_over`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Masks.mask_lower_bound_over` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

Reindexing the cover sum gives the mask inequality over every field outside characteristic two, with the same threshold and coefficient.

**Theorem 1.3 (mask_eq_cover).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Masks.mask_eq_cover`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Masks.mask_eq_cover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

Reindex the polynomial sum along the equivalence between valid masks and covers.

**Theorem 1.4 (mask_lower_bound).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Masks.mask_lower_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Masks.mask_lower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

The equality of formal polynomials transfers the quantitative matching bound to valid masks.

## References

- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Masks.mask_eq_cover`
- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Masks.mask_eq_cover_over`
- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Masks.mask_lower_bound`
- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Matching/Masks.mask_lower_bound_over`
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Matching/Covers](Covers.md)
