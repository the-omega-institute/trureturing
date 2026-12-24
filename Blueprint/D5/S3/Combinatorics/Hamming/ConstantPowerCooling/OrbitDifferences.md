# Counting common points

## Abstract

Differences of moving block rows.

**Theorem 1.1 (A single formula for all shifts).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OrbitDifferences.orbit_differences`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OrbitDifferences.orbit_differences` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In each moving point fiber, a coordinate contributes when it belongs to the first offset set and its translate back belongs to the second. Orbit injectivity and the disjoint fiber cover identify their sum with the moving part of the intersection. Add one fixed point exactly when the two blocks have the same fixed neighbor. Distinct fibers give two differences at every shift. Within one row the counts are one away from zero and ten at zero.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OrbitDifferences.orbit_differences`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ExteriorOrbits](ExteriorOrbits.md)
