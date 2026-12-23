# Exact Octant Locality at Arbitrary Width

## Abstract

A middle voxel and a pair of holes give the exact nonlinear locality radius at any width.

**Theorem 1.1 (Sharp radius for all positive block widths).**

$$(\exists T, \operatorname{Local}\left(r, T\right) \land \operatorname{Realizes}\left(T\right)) \Leftrightarrow 2w - 1 + \operatorname{floor}\left(\frac{w}{2}\right) \le r$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Sufficiency/WideOctantLocality.radius_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a positive integer w, the carrier consists of the integer voxels in the cube with side length 2w. Each coordinate is in the lower or upper half, giving eight width-w blocks. The desired coarse output at a block is the OR of its own full-occupancy bit and those of its three face neighbors. A fine update is an arbitrary deterministic Boolean map. A voxel's output can depend on the input only within Manhattan radius r, a natural number. Exact realization holds on every fine state.

For the base block let m be the integer part of w/2. At (m,m,m), a tangential coordinate of any relevant voxel differs by at most m. In the normal coordinate of a face neighbor the difference is at most 2w-1-m. In the target block itself the distance is at most 3m, which is at most 2w-1+m. The middle voxel sees all four blocks within 2w-1+m. Reflect each coordinate belonging to the upper half to transport the cover to any target octant.

Choose one hole per contributing block, with holes (2w-1,0,0) and (0,2w-1,w-1) in the positive x and y neighbors of the base block. Their Manhattan distance is 5w-3. The criterion NonlinearOctantLocality.realizes_iff forces some output voxel to see both holes whenever a local realization exists. The triangle inequality gives twice r at least 5w-3. Its integer threshold is 2w-1+m.

At widths one, two and four the least radii are one, four and nine. The result concerns arbitrary states on a single wall-free cube. Uniformly inflated seeds are a smaller domain in which a particular dilation can use a smaller radius.

**Theorem 1.2 (A monotone realizing update at every allowed radius).**

$$\begin{aligned}2w - 1 + \operatorname{floor}\left(\frac{w}{2}\right) \le r \Rightarrow \operatorname{Local}\left(r, R_{r}\right) \land \operatorname{Realizes}\left(R_{r}\right) \land\\\operatorname{Monotone}\left(R_{r}\right) \land \operatorname{FixedUniform}\left(R_{r}\right) \land \operatorname{Equivariant}\left(R_{r}\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Sufficiency/WideOctantLocality.canonical_rule` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For voxel p, the canonical local rule R_r is the OR over the four relevant blocks of the AND of bits in the visible part of that block. Each full input block forces all relevant outputs true. If all outputs in a target block are true, at its middle voxel the visible part of each relevant block is the whole block. A positive local test there witnesses a full input block.

For arbitrary positive w and every r at or above the sharp bound, the rule is local and monotone. Clamping the single coordinate that can cross into a face-neighbor shows each participating block meets the voxel's observation already by radius w. Thus the rule fixes the all-zero state as well as the all-one state. Each signed permutation preserves Manhattan distances and permutes the observed groups, so it commutes with the rule.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Sufficiency/WideOctantLocality.canonical_rule`
- Truth anchor: `D5/S3/ConceptDynamics/Sufficiency/WideOctantLocality.radius_iff`
- Dependency: [D5/S3/ConceptDynamics/Sufficiency/NonlinearOctantLocality](NonlinearOctantLocality.md)
