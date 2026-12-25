# The one-axis affine unit group

## Abstract

The affine units on one digit form the alternating permutation group.

**Theorem 1.1 (Affine units are exactly the even permutations).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/AxisAlternating.axisAffineUnits_eq_even`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/AxisAlternating.axisAffineUnits_eq_even` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the same multiplication and addition tables as the affine operator. A nonzero translation consists of two disjoint swaps. A nonzero scaling has cube equal to the identity, so its sign also has cube one and must be one. Their composition is even. Evaluation at zero and one recovers the two coefficients, giving twelve distinct permutations. The alternating group on four letters also has twelve elements, so every even permutation occurs.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/AxisAlternating.axisAffineUnits_eq_even`
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/RationalExtension](RationalExtension.md)
