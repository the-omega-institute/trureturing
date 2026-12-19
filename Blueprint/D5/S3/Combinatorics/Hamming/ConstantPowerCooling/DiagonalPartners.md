# Distinct diagonal partners

## Abstract

The partner constraints permit at most one nonfull diagonal position.

**Theorem 1.1 (Avoiding the single possible gap).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/DiagonalPartners.diagonal_partner_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/DiagonalPartners.diagonal_partner_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For two nonfull indices, choose an occupied cross position to identify the row and column labels. Two full indices give disjoint pairs of further positions, so at least one pair avoids the gap. The common label then belongs to both partners of that full index. They already share a different light point, contradicting their intersection bound.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/DiagonalPartners.diagonal_partner_bound`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilMatching](PencilMatching.md)
