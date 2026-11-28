# Rational quaternion realization of three readings

## Abstract

Which complementary probe readings can an entire group realize?

**Theorem 1.1 (Prescribed rational overlap and complementary probe readings).**

Lean statement: `D5/S3/Quantum/AURICOmega/RationalQuaternionReadingRealization.exists_rational_group_kernel_with_readings`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalQuaternionReadingRealization.exists_rational_group_kernel_with_readings` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let t and d be rational, with t nonnegative and d squared at most one minus t. There is a nonabelian group G, a rational kernel K on G, and two points y and z such that K(1, y) equals t, K(1, z) equals (1 + d)/2, and K(y, z) equals (1 − d)/2. The probe readings sum to one and differ by d. The same symmetric kernel takes values in [0, 1], takes the value one precisely on the diagonal, and attains zero. Both left and right translation preserve all readings. Every finite Gram form is nonnegative for weights in any linearly ordered field.

Choose positive rational parameters A and B in a quaternion algebra. The group consists of the rational elements of weighted square norm one. The kernel is half of one plus their weighted inner product. Multiplicativity of the norm gives both translation laws, and the finite Gram form is a sum of five weighted squares. The negative identity has zero reading against the identity. Explicit elements in the i and j directions do not commute.

Choose y with real component 2t − 1. For t below one, take the component of z along 1 − y to be d times (1 − y) divided by 2(1 − t). A perpendicular coordinate fills the remaining square norm 1 − d²/(1 − t). The real component of z is d, which gives the two complementary readings. At t equal to one, d is zero. Take y to be the identity and z to be the unit imaginary quaternion j of square −1. Both readings then equal one half. The group and the kernel may depend on (t, d).

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalQuaternionReadingRealization.exists_rational_group_kernel_with_readings`
