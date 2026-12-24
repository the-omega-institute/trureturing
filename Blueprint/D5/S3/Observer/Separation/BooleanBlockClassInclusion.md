# Inclusion of Boolean Block Function Classes

## Abstract

Exact containment of whole-function classes realized from one Boolean summary per indexed block.

**Definition 1.1 (Restricting an input to a block).**

Lean statement: `D5/S3/Observer/Separation/BooleanBlockClassInclusion.blockInput`

*Formalization.* `D5/S3/Observer/Separation/BooleanBlockClassInclusion.blockInput` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An input assigns a Boolean value to each position. A map from positions to block labels specifies which positions are read by each block.

**Definition 1.2 (One bit per block).**

Lean statement: `D5/S3/Observer/Separation/BooleanBlockClassInclusion.Realizes`

*Formalization.* `D5/S3/Observer/Separation/BooleanBlockClassInclusion.Realizes` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each block emits one Boolean value from its restricted input. An arbitrary outer function reads the tuple of these values. The representation must be correct on the full input cube.

**Definition 1.3 (Refinement by singleton blocks).**

Lean statement: `D5/S3/Observer/Separation/BooleanBlockClassInclusion.SingletonRefinement`

*Formalization.* `D5/S3/Observer/Separation/BooleanBlockClassInclusion.SingletonRefinement` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each new nonempty block is contained in one old block. An old block with two or more new blocks in it requires every such new block to be a singleton.

**Theorem 1.4 (Exact criterion for universal containment).**

Lean statement: `D5/S3/Observer/Separation/BooleanBlockClassInclusion.inclusion_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/BooleanBlockClassInclusion.inclusion_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For arbitrary position and block label types and an output type with three distinct values, inclusion of the old realized class in the new one is equivalent to refinement by splitting entire blocks into singletons. Empty indexed blocks are allowed.

If a new block merges two positions from different old blocks, two old block messages can isolate three different outputs by changing only those positions. One Boolean summary of the merged block allows at most two outputs with the exterior fixed. For a split old block with a nonsingleton new piece, an exterior position of the same old block can select either of two positions in that piece. The three choices of local input are distinguished by exterior tests, leaving a one-bit obstruction even when the target uses two output values.

For sufficiency, an intact block sends its old bit, and a singleton part of a split block sends its input value. The outer function can reconstruct all old bits, including each empty block's constant value. The use of the full product permits both fixed exteriors and independent tests. The three-output hypothesis is needed for the general merge obstruction. With only Boolean outputs a single block containing all positions can compute any target.

For surjective block labels on finite block types of the same size, containment gives a surjection from the new labels to the old ones. Equal cardinality makes it bijective, so the blockings coincide up to renaming.

## References

- Truth anchor: `D5/S3/Observer/Separation/BooleanBlockClassInclusion.Realizes`
- Truth anchor: `D5/S3/Observer/Separation/BooleanBlockClassInclusion.SingletonRefinement`
- Truth anchor: `D5/S3/Observer/Separation/BooleanBlockClassInclusion.blockInput`
- Truth anchor: `D5/S3/Observer/Separation/BooleanBlockClassInclusion.inclusion_iff`
- Dependency: [D5/S3/Observer/Separation/FixedBlockBoolean](FixedBlockBoolean.md)
