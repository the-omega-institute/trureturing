# Cubic Octant Coarse Maps

## Abstract

Cube rotations and locality classify the coarse maps of binary linear voxel updates.

**Theorem 1.1 (Zero, identity and the antipodal pullback).**

$$\begin{aligned}(\exists T, \operatorname{Local}\left(d, T\right) \land Q \circ T = g \circ Q \land \\(\forall R, T \circ R = R \circ T))\\\Leftrightarrow g = 0 \lor g = \operatorname{id} \lor (3 \le d \land g = (b \mapsto b \circ A))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Sufficiency/CubicOctantCoarseMaps.realizable_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each voxel is indexed by two triples of bits, its octant j and its internal location u. The block index identifies the eight internal triples with the eight coordinates of a binary block. A signed axis permutation r has determinant one when its axis-permutation sign equals its reversal parity. It acts on both triples by the same coordinate permutation and bit complement. Its fine pullback R takes a voxel array x to the array with value x(r(j), r(u)).

Q takes either the nonzero test or the all-ones test in each octant. The theorem quantifies over either choice, every natural radius d, and every function g on the eight Boolean summary bits. T is a binary linear endomorphism of the voxel array. Local means that agreement on the input blocks within Hamming distance d of an output octant implies equality of that whole output block. A complements every coordinate of an octant, and g may pull back the summary along A.

A full or zero fine block realizes any summary bit. The descended map therefore inherits equivariance. Each coarse row is zero or a copy. By transitivity, either all rows are zero or the copies form an equivariant input selector. The three-cycle of coordinate axes fixes the base octant and only its antipode as a second possible selector image. Transport determines the other rows.

The zero input and a state occupied only in the opposite octant agree inside every radius below three at the base. Their opposite-octant bits differ, so the antipodal pullback requires radius at least three. Central voxel inversion commutes with every rotation and attains radius three. The zero and identity voxel maps attain radius zero.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Sufficiency/CubicOctantCoarseMaps.realizable_iff`
- Dependency: [D5/S3/ConceptDynamics/Sufficiency/BlockOccupancyDescent](BlockOccupancyDescent.md)
- Dependency: [D5/S3/ConceptDynamics/Sufficiency/FullBlockOccupancyDescent](FullBlockOccupancyDescent.md)
