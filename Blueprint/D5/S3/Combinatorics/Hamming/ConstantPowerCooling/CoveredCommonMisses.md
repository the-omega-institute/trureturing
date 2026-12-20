# Common misses of a covered pair

## Abstract

Deleting a covering block controls common nonneighbors of its points.

**Theorem 1.1 (Covered pairs in a packing on 112 points).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CoveredCommonMisses.packedGraph_covered_misses_112`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CoveredCommonMisses.packedGraph_covered_misses_112` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a covered pair with replications ten minus a and ten minus b, the number of common nonneighbors is at most 2 + a + b + ab. In the argument of Research 23, deleting the unique eleven-block through the pair decreases both replications by one. Linearity makes all eleven points of the deleted block additional common nonneighbors. The bound for uncovered pairs now gives the result.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CoveredCommonMisses.packedGraph_covered_misses_112`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PackingCommonMisses](PackingCommonMisses.md)
