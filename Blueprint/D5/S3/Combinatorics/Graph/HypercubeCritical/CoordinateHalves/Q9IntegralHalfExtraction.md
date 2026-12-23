# Integral extraction of Huang half components

## Abstract

Integral extraction of Huang half components

**Theorem 1.1 (A separated integral piece has a ternary opposite lift).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/Q9IntegralHalfExtraction.integral_half_extraction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/Q9IntegralHalfExtraction.integral_half_extraction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let a and b be separated pieces in the first half of a Huang word. If a is integral, its opposite lift u = (3I − T)a is integral as well. Transverse orthogonality makes the sum of u(x)(u(x) − w(x)) zero, where w is the ternary opposite half of the whole word.

Each summand is nonnegative because a nonzero integer has magnitude at least one. At every site where u is nonzero, equality gives u(x) = w(x) and the complementary lift vanishes.

For a balanced cubic support in Q9, the extracted word saturates all three neighbors of each of its nonzero sites. A connected support therefore stays connected in each coordinate half. This removes disconnected compressions from the 39-point half search in Hong–Wu–Xia Problem 2.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/Q9IntegralHalfExtraction.integral_half_extraction`
- Dependency: [D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/Q9HalfExtraction](Q9HalfExtraction.md)
- Dependency: [D5/S3/Combinatorics/Graph/HypercubeCritical/SupportedEigenSaturation](../SupportedEigenSaturation.md)
