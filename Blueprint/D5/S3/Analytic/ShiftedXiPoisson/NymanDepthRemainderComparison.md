# Uniform depth comparison for mixed-rate resolvent remainders

## Abstract

Uniform depth comparison for mixed-rate resolvent remainders

**Theorem 1.1 (Compare the remainders at two positive depths).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanDepthRemainderComparison.depthRemainder_compare`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanDepthRemainderComparison.depthRemainder_compare` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 < a ≤ b and s ≥ 0, the jth remainder decreases from a to b. Its value at a is at most (b/a)^(m+j) times its value at b. The positive remainder recursion separates the m factors that depend on depth from the two unit-rate factors. At each recursion step, the inverse-depth factor and the order of the tail account for the exponent.

**Theorem 1.2 (Integrate the relative depth bound).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanDepthRemainderComparison.depthRemainderMass_compare`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanDepthRemainderComparison.depthRemainderMass_compare` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The half-line mass of the (j+1)st remainder satisfies the same relative bound with exponent m+j+1. Both positive-depth kernels are integrable on u > 0 and the common factor 4/π preserves the inequalities.

**Theorem 1.3 (A uniform modulus on a ray bounded away from zero).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanDepthRemainderComparison.depthRemainder_depth_lipschitz`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanDepthRemainderComparison.depthRemainder_depth_lipschitz` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For fixed spectral input s ≥ 0 and depths at least lo > 0, the relative estimate bounds the difference by a constant times the depth difference. Factoring the difference of powers gives the explicit constant in terms of the lower endpoint remainder.

**Theorem 1.4 (A uniform modulus for the integrated mass).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanDepthRemainderComparison.depthRemainderMass_depth_lipschitz`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanDepthRemainderComparison.depthRemainderMass_depth_lipschitz` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The same difference-of-powers argument applies to the integrated remainder. This modulus controls the change in the retained integral terms when the root comparison changes the depth. The constant applies to the entire ray above the positive lower endpoint.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanDepthRemainderComparison.depthRemainderMass_compare`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanDepthRemainderComparison.depthRemainderMass_depth_lipschitz`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanDepthRemainderComparison.depthRemainder_compare`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanDepthRemainderComparison.depthRemainder_depth_lipschitz`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteGapMovingDepth](NymanFiniteGapMovingDepth.md)
