# The bordered Pfaffian comparison

## Abstract

The bordered Pfaffian comparison.

**Theorem 1.1 (The bordered Pfaffian comparison).**

$$v\left(0\right) = 0, NonnegativeCoefficients\left(m, B\right), NondecreasingThrough\left(v, m\right) \to c \cdot PfOnInterval\left(m, B\right) \le PfOnInterval\left(m + 2, Border\left(m, B, v, c\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/TwoBoundaryPfaffian.bordered_ge_corner` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The interior B uses labels 1 through m and has nonnegative padded interval coefficients. The last-edge sequence satisfies v(0) = 0 and is nondecreasing from 0 through m. The border adjoins labels 1 and m+2 to the shifted interior, with first-edge values 1 and corner c. The zero-corner Pfaffian is nonnegative. The arbitrary real corner contributes c times the interior Pfaffian with positive sign.

## References

- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/TwoBoundaryPfaffian.bordered_ge_corner`
- Dependency: [D5/S3/Combinatorics/PerfectMatchings/IntervalPfaffianPolynomial](IntervalPfaffianPolynomial.md)
