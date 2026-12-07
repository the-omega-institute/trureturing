# The one-based Pfaffian convention

## Abstract

The one-based Pfaffian convention.

**Theorem 1.1 (The one-based Pfaffian convention).**

$$Pf\left(Shift\left(w\right)\right) = PfOnInterval\left(2 \cdot k, w\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/PfaffianAuthorMatching.pfaffian_oneBased` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each natural half-order k and each natural-indexed matrix w over a commutative ring, restrict w to labels 1 through 2k. The shift sends each zero-based rank i to i+1. The inverse follows the unique edge incident to each label. Each term preserves its product and crossing sign.

## References

- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PfaffianAuthorMatching.pfaffian_oneBased`
- Dependency: [D5/S3/Combinatorics/PerfectMatchings/AlternatingCyclePfaffian](AlternatingCyclePfaffian.md)
- Dependency: [D5/S3/Combinatorics/PerfectMatchings/IntervalPfaffianPolynomial](IntervalPfaffianPolynomial.md)
- Dependency: [D5/S3/Combinatorics/PerfectMatchings/PfaffianMatchingOrder](PfaffianMatchingOrder.md)
