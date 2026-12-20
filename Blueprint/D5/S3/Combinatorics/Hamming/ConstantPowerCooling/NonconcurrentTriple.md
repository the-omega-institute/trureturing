# Four possible pairs of points

## Abstract

Extensions of three nonconcurrent rows.

**Theorem 1.1 (At most four odd-use six-sets).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/NonconcurrentTriple.nonconcurrent_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/NonconcurrentTriple.nonconcurrent_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix distinct rows A, B and C with no common point. Their intersections with A give two disjoint pairs. The three added rows cover these four points, so one added row contains two. They must belong to different pairs because any two points lie on just two rows. Each of the four choices determines a fourth row besides A, B and C. Two-row uniqueness determines the rest.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/NonconcurrentTriple.nonconcurrent_bound`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwoRowUniqueness](TwoRowUniqueness.md)
