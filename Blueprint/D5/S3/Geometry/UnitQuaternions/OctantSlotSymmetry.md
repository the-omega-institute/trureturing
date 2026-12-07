# Coordinate permutations of octant addresses

## Abstract

When can a coordinate permutation of the four-child mesh act on the endpoints of its addresses?

An address word records at each stage the central child or one of three corners labeled in cyclic coordinate order. Coordinate permutations fix the central symbol and act on each corner label. To relate these words to the geometric subdivision, start with the three labeled coordinate vertices. In a central child label each midpoint by the missing vertex label. In a corner child keep its vertex label and give each midpoint the label of the other endpoint of its edge. Both rules commute with coordinate relabeling at every stage. The Lean results below start from the resulting symbolic action on digits. The arrows of a pair groupoid are ordered pairs of objects. A simultaneous relabeling preserves composition, and exchanging endpoints reverses it. The question is whether the word addresses can be identified with these arrows equivariantly.

**Definition 1.1 (The two-digit involution).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/OctantSlotSymmetry.encode`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/OctantSlotSymmetry.encode` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Write * for the center. All four equal pairs are fixed. For cyclic corners i,j,k interchange (*,i) with (j,k), and interchange (i,*) with (k,j). This accounts for all sixteen pairs. The same table decodes an address.

**Theorem 1.2 (Concatenating two-digit blocks).**

$$\operatorname{E}\left(\operatorname{g}\left(w\right)\right) = \operatorname{A}\left(g, \operatorname{E}\left(w\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OctantSlotSymmetry.evenEncoder_natural` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any index set I, encode each of its pairs of digits. Collect the first outputs into one string indexed by I and the second outputs into another. This is a bijection E. For any permutation g of the three corners and any input w, encoding after g gives the same result as applying g to the endpoint strings of E(w), then exchanging them if g reverses the cyclic order. In the displayed equality A denotes this action. A permutation reverses order precisely when the image of 1 is not the successor of the image of 0, with corner labels modulo three.

An even permutation preserves the cyclic order in the block table. An odd permutation reverses it and exchanges the two outputs. Applying the block identity in each coordinate proves the result. For k consecutive blocks this addresses the faces at depth 2k by ordered pairs of words on k four-valued symbols. There are 4^k objects.

**Theorem 1.3 (The rotation obstruction at odd depth).**

$$\operatorname{mod}\left(\operatorname{card}\left(Y\right), 3\right) = 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OctantSlotSymmetry.card_objects_mod_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let I be any index set and Y any finite object set. Suppose a bijection from I-indexed digit words to Y × Y carries cyclic rotation of each digit to application of one map s to both endpoints. Then the cardinality of Y is congruent to one modulo three. No order or invertibility hypothesis on s is required.

The all-center word is the unique fixed word. Its image supplies a fixed object. For every fixed object y, the diagonal arrow (y,y) is fixed and therefore has that word as its preimage. Thus s fixes exactly one object. Three rotations act trivially, so applying this fact to diagonal arrows yields s cubed equal to the identity. The fixed-point congruence for a prime-power root of the identity gives the result. At depth L there are 2^L objects, which has residue two at odd L. At depth three an order-dividing-three action on eight objects has two, five, or eight fixed objects, giving four, twenty-five or sixty-four fixed arrows in place of the single all-center face.

**Theorem 1.4 (Prescribing a literal transpose).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/OctantSlotSymmetry.literal_transpose_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OctantSlotSymmetry.literal_transpose_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose there is at least one digit position, and reflection fixing corner zero is represented by a literal endpoint swap. No cyclic coordinate rotation can then act by a simultaneous endpoint map, even when that map may be followed by a swap. Indeed, the literal swap commutes with every such operation. Thus the word rotation and reflection would commute. On the constant corner-zero word they give opposite nonzero corners in the two orders.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantSlotSymmetry.card_objects_mod_three`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantSlotSymmetry.encode`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantSlotSymmetry.evenEncoder_natural`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantSlotSymmetry.literal_transpose_obstruction`
