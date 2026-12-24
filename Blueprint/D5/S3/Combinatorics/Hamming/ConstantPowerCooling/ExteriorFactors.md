# Three colors on seven rows

## Abstract

Two-factorizations of exterior row classes.

**Theorem 1.1 (Factorization from six traces).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ExteriorFactors.exterior_factors`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ExteriorFactors.exterior_factors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Six four-point traces on a seven-point set determine a closure. For each core point, the three core rows missing it color the pairs of exterior rows through it. Each color supplies two neighbors per vertex. Unique exterior ownership separates the colors, so the three pairs exhaust all six neighbors. Two triangles of distinct colors force a common center and the complementary triangle in the third color.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ExteriorFactors.exterior_factors`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ThirdTriangle](ThirdTriangle.md)
