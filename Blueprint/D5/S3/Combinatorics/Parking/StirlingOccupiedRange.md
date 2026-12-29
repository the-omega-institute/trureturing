# Exact occupied interval of Stirling parking

## Abstract

StirlingOccupiedRange

**Theorem 1.1 (No repeated actual parking spot).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingOccupiedRange.stirling_spots_nodup`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingOccupiedRange.stirling_spots_nodup` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual least-vacant parking spots of every Stirling permutation are pairwise distinct.

**Theorem 1.2 (Exact positive occupied interval).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingOccupiedRange.stirling_spots_mem_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingOccupiedRange.stirling_spots_mem_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every Stirling permutation of order m, a natural spot occurs in the actual parking output exactly when it is positive and at most twice m, including the empty case m equal to zero.

## References

- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingOccupiedRange.stirling_spots_mem_iff`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingOccupiedRange.stirling_spots_nodup`
- Dependency: [D5/S3/Combinatorics/Parking/StirlingOrbitSeed](StirlingOrbitSeed.md)
