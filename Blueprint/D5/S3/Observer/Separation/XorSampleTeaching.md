# Teaching a two-block XOR target

## Abstract

A connected labeled sample teaches a two-block XOR target when it excludes a rectangular fiber of either color.

**Theorem 1.1 (Connectivity and the two color witnesses).**

Lean statement: `D5/S3/Observer/Separation/XorSampleTeaching.teaches_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/XorSampleTeaching.teaches_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take two Boolean labelings that each attain both values. Their XOR defines a target on the full product. The pair domain is identified with the dependent product in the fixed-block teaching predicate. Each sampled pair gives an edge in a bipartite graph containing all vertices of both blocks.

The sample teaches the target exactly when this graph is connected and each color has a witness. A witness for a color is an edge of the other color with each endpoint incident to an edge of the given color. A disconnected graph permits flipping both labelings on a component. If a color lacks a witness, its incident vertices on the two sides give a rectangular color fiber consistent with the sample.

Every two-input Boolean table is XOR, its complement, or has a rectangular fiber of some color. The witnesses exclude the last case. The two parity tables give candidates whose differences from the target labels propagate along paths, so connectivity determines the full function.

**Theorem 1.2 (The sharp sample budget).**

Lean statement: `D5/S3/Observer/Separation/XorSampleTeaching.teaching_budget_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/XorSampleTeaching.teaching_budget_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For finite blocks, the least sample size is four when both blocks have two points, and the total number of vertices minus one otherwise. Connectivity imposes the latter lower bound, and the witnesses require at least two edges of each color.

If one side has at least three points, take three with alternating labels on that side and two differently labeled points on the other. A path through those five vertices supplies both witnesses. Attaching the remaining vertices as leaves gives a sample of the required size. When both sides have two points, observing the four pairs suffices.

## References

- Truth anchor: `D5/S3/Observer/Separation/XorSampleTeaching.teaches_iff`
- Truth anchor: `D5/S3/Observer/Separation/XorSampleTeaching.teaching_budget_iff`
- Dependency: [D5/S3/Observer/Separation/FixedBlockTeaching](FixedBlockTeaching.md)
