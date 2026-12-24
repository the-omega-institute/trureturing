# Observation Support of Extensive Block Descent

## Abstract

Exact required observations for extensive local realization with full-block readout.

**Theorem 1.1 (Necessary and sufficient observation support).**

$$(\exists T, \operatorname{Local}\left(N, T\right) \land \operatorname{Realizes}\left(b, J, T\right) \land \operatorname{Extensive}\left(T\right)) \Leftrightarrow \operatorname{Support}\left(b, J, N\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Sufficiency/ExtensiveObservation.realizes_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let X and I be arbitrary types, b a map from X to I, J a participating-block relation on I, and N(p) a set of observed voxels for each p in X. A block indexed by i is the fiber of b over i and is full when every voxel in it is lit. An empty block is full by vacuity. The desired coarse output at i is true when at least one participating block is full. Locality requires equal input restrictions to N(p) to give equal output at p. Extensivity requires preserving every lit input voxel.

The condition Support holds when for each target index i, some participating block is empty, or i itself participates and every p in its block observes p and all voxels in every other participating block. The first alternative makes the desired coarse output constant one. In its absence, a state lit only in the target block forces that block to participate. This argument also handles an empty target block.

For a target without an empty participant, force observation of a voxel q in another participating block, make p the sole hole of the target block and q the sole hole of q's block, keeping all other blocks unlit. Extensivity leaves p as the only possible output hole, while filling q forces the target output full. The two inputs differ only at q, which therefore belongs to N(p). Taking q=p with the target itself as participating block proves observation of p. No finiteness or surjectivity hypothesis is required.

**Theorem 1.2 (A monotone least extensive realizing rule).**

$$\begin{aligned}(\operatorname{Local}\left(N, R_{b,J}\right) \land \operatorname{Realizes}\left(b, J, R_{b,J}\right) \Leftrightarrow \operatorname{Support}\left(b, J, N\right)) \land\\\operatorname{Extensive}\left(R_{b,J}\right) \land \operatorname{Monotone}\left(R_{b,J}\right) \land \operatorname{DominanceCriterion}\left(b, J, R_{b,J}\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Sufficiency/ExtensiveObservation.canonical_rule` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The rule ORs the presence of an empty participating block, the queried input voxel, and full occupancy of another participating block. Under Support this rule is local, since the first case is constant and the remaining tests use only the prescribed observations. Full coarse output forces each target voxel lit. Under Support, a negative coarse output has a target input hole, which the rule preserves. A comparison rule dominates this rule pointwise exactly when it is extensive and fills every coarse-positive target. The rule is also monotone independently of Support. Its simultaneous locality and exact realization are equivalent to Support.

When all blocks are nonempty and each block participates in its own output, each voxel must observe itself and every voxel of each other participating block. The rule has no need to read the remaining voxels of its own block. This result specifies observation support for arbitrary sets of voxels. It does not identify a finite computation for infinite observation sets.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Sufficiency/ExtensiveObservation.canonical_rule`
- Truth anchor: `D5/S3/ConceptDynamics/Sufficiency/ExtensiveObservation.realizes_iff`
- Dependency: [D5/S3/ConceptDynamics/Sufficiency/NonlinearOctantLocality](NonlinearOctantLocality.md)
