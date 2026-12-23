# Exact Nonlinear Octant Locality

## Abstract

Local Boolean realization of a disjunction of full groups and the sharp voxel radius on the cube.

**Theorem 1.1 (Criterion in terms of observed holes).**

$$(\exists F, \operatorname{Local}\left(N, F\right) \land \operatorname{Realizes}\left(B, F\right)) \Leftrightarrow \operatorname{Hole}\left(B, N\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Sufficiency/NonlinearOctantLocality.realizes_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let X be the input index type, P the output index type and I the group index type, with arbitrary cardinalities. B(i) and N(p) are subsets of X. The target tests whether any B(i) is entirely true. A realizing family assigns one Boolean output F(x,p) to each p. Locality means that equal values on N(p) give equal outputs at p. Realization means the conjunction of all outputs equals the target for every Boolean input x.

Hole denotes the condition that every subset H of X meeting all B(i) has a common observation N(p) for which H intersect N(p) still meets all B(i). Groups are allowed to overlap or be empty, and empty index or output types are included.

The least local output compatible with every positive state is true at p exactly when some B(i) has all of its observed inputs true. Any feasible local output must be true there, since the unobserved inputs can be completed to a full B(i). A negative input has a zero set meeting every B(i), and the hole condition provides an output at which all groups have an observed zero. Conversely, apply any realizing family to the input whose zeros are exactly H. An output must be false, which forces an observed zero in every group.

**Theorem 1.2 (Minimum Manhattan radius four).**

$$(\exists T, \operatorname{Local}\left(r, T\right) \land \operatorname{Realizes}\left(T\right)) \Leftrightarrow 4 \le r$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Sufficiency/NonlinearOctantLocality.radius_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coordinate triples of a voxel are represented by octant bits j and internal bits u, with physical position 2j+u in the cube of side four. Each output octant requires the disjunction of its own and its three face-adjacent full-occupancy bits. Local requires each output voxel to depend only on voxels within nonnegative integer Manhattan radius r. Realizes requires the full-occupancy commuting equality on every one of the binary voxel arrays. The existential quantifier ranges over every deterministic Boolean update.

For the lower octant, place one hole in each relevant source block. In the positive x and y adjacent blocks, choose respectively the holes (3,0,0) and (0,3,1). Their distance is seven, so a ball of radius at most three cannot contain both. The generic criterion rules out every such local realization. At radius four the inward corner (1,1,1) observes the entirety of all four relevant blocks. The other target octants have the same bound by reflections. This establishes the criterion for all inputs and every radius at least four.

**Theorem 1.3 (Monotone symmetric realization at the optimum).**

$$\begin{aligned}4 \le r \Rightarrow \operatorname{Local}\left(r, R_{r}\right) \land \operatorname{Realizes}\left(R_{r}\right) \land\\\operatorname{Monotone}\left(R_{r}\right) \land \operatorname{FixedUniform}\left(R_{r}\right) \land \operatorname{Equivariant}\left(R_{r}\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Sufficiency/NonlinearOctantLocality.canonical_rule` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each output voxel p, test whether at least one of the four participating input blocks has all its voxels within the radius-r observation at p true. The rule R_r sets the bit of p to this test. The first theorem proves it realizes the full-occupancy coarse update. It is local and monotone since each observed group test is a conjunction of input bits.

Every relevant block meets every radius-four output observation: clamp the coordinate of p to the participating input block in the single coordinate that may differ. Hence the all-zero input stays zero. The all-one input also stays one. Every signed axis permutation (including proper rotations) acts on both binary triples by the same signed permutation. It preserves Manhattan distance, the octant partition and face adjacency. Reindexing the relevant blocks and their observed voxels therefore commutes with the canonical rule.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Sufficiency/NonlinearOctantLocality.canonical_rule`
- Truth anchor: `D5/S3/ConceptDynamics/Sufficiency/NonlinearOctantLocality.radius_iff`
- Truth anchor: `D5/S3/ConceptDynamics/Sufficiency/NonlinearOctantLocality.realizes_iff`
- Dependency: [D5/S3/ConceptDynamics/Sufficiency/CubicOctantCoarseMaps](CubicOctantCoarseMaps.md)
