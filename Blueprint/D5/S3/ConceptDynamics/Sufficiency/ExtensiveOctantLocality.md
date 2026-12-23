# Sharp Octant Locality with Extensivity

## Abstract

Preserving occupied voxels fixes the location of a single-hole obstruction.

**Theorem 1.1 (Sharp extensive realization radius at every positive width).**

$$(\exists T, \operatorname{Local}\left(r, T\right) \land \operatorname{Realizes}\left(T\right) \land \operatorname{Extensive}\left(T\right)) \Leftrightarrow 4w - 3 \le r$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Sufficiency/ExtensiveOctantLocality.extensive_radius_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each positive integer block width w and natural radius r, use the eight width-w blocks of the wall-free 2w-sided voxel cube. Full occupancy is the coarse readout. The coarse rule takes the OR of the target block and its three face neighbors. Realization holds on every binary input. Extensivity requires a lit input voxel to remain lit.

Place a unique hole in every block, with p=(0,0,0) in the lower block and q=(2w-1,w-1,w-1) in its positive first-axis neighbor. The lower output must be nonfull, and extensivity forces its only possible hole to be p. Filling q forces the lower output to be full. The two inputs differ only at q and the outputs differ at p, so the sensing radius must cover their Manhattan distance 4w-3.

At radius 4w-3, every target voxel sees its entire block and all three face neighbors. The three coordinate differences are bounded by w-1 apiece within a block. At most one of those bounds increases to 2w-1 between face neighbors. This gives radii five and thirteen at widths two and four.

**Theorem 1.2 (An extensive, monotone and equivariant realizing rule).**

$$\begin{aligned}4w - 3 \le r \Rightarrow \operatorname{Local}\left(r, E_{r}\right) \land \operatorname{Realizes}\left(E_{r}\right) \land\\\operatorname{Extensive}\left(E_{r}\right) \land \operatorname{Monotone}\left(E_{r}\right) \land \operatorname{FixedUniform}\left(E_{r}\right) \land \operatorname{Equivariant}\left(E_{r}\right) \land \operatorname{LeastExtensiveRealizer}\left(E_{r}\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Sufficiency/ExtensiveOctantLocality.canonical_extensive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive w and any r at or above the sharp bound, take the pointwise OR of the input voxel and the canonical local rule from WideOctantLocality.canonical_rule. The local rule tests whole source blocks at these radii. If a contributing block is full, all outputs in the target are lit. Otherwise any target input hole remains a hole. The new rule is local and extensive, is monotone, fixes the two uniform states and commutes with every signed axis permutation. It is pointwise least among all extensive exact realizing updates: such an update must retain a lit input voxel, and it must light every target voxel whenever the coarse output is true.

This result constrains arbitrary-state extensive rules on the bounded eight-block cube. A fixed nearest-neighbor dilation or a multi-step schedule has its own realization conditions.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Sufficiency/ExtensiveOctantLocality.canonical_extensive`
- Truth anchor: `D5/S3/ConceptDynamics/Sufficiency/ExtensiveOctantLocality.extensive_radius_iff`
- Dependency: [D5/S3/ConceptDynamics/Sufficiency/WideOctantLocality](WideOctantLocality.md)
