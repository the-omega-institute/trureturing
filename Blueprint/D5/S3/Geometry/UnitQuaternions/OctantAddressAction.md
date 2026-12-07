# Geometric coordinates and matrix-unit addresses

## Abstract

At positive even depths, every coordinate permutation can respect arrow composition up to reversal.

The initial face has one vertex at each of the three coordinate axes. A face chart labels its vertices with the inherited coordinate labels. Each address records a central choice or one of three corner choices at every step. To assign matrix-unit addresses is to identify the depth-L faces with the arrows of the pair groupoid on 2^L objects.

**Theorem 1.1 (The geometric split with inherited labels).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/OctantAddressAction.chart_split`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OctantAddressAction.chart_split` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At each corner keep the retained vertex label. Give the midpoint of an adjacent edge the label of its other endpoint. In the center give each midpoint the missing vertex label. These charts have the same vertices as the three original corner children and the original central child. The central vertex list uses a cyclic shift to match the order in the original split.

**Theorem 1.2 (Coordinate action on all depth addresses).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/OctantAddressAction.mesh_coordinates_natural`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OctantAddressAction.mesh_coordinates_natural` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every depth and coordinate permutation, replacing each corner letter by its image and retaining each central letter gives the face with both the axes and the inherited labels permuted. Permuting coordinates commutes with edge sums. In the center the two summands may exchange order, and at a corner the retained vertex is carried to the corresponding retained vertex.

**Theorem 1.3 (The exact even-depth criterion).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/OctantAddressAction.depth_parity`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OctantAddressAction.depth_parity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At positive depth L, there is an addressing in which every coordinate permutation preserves or reverses arrow composition if and only if L is even. Composable arrows (i,j) and (j,k) have composite (i,k). Comparing their images with the identities at their ends shows that a composition-preserving permutation relabels both objects by the same permutation. In the reversing case it also swaps the endpoints.

An order-three rotation cannot reverse composition, since its cube acts as the identity and the object set has at least two elements. It fixes just the all-center word. Consequently the number of objects is one modulo three, which forces L to be even. For even L, split the word into two equal halves and apply the two-digit encoder to corresponding positions. Collect the first and second outputs into the two endpoint strings.

**Theorem 1.4 (Compatible subgroups at odd depth).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/OctantAddressAction.odd_subgroups`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OctantAddressAction.odd_subgroups` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At odd depth a compatible subgroup contains at most one nonidentity permutation. A subgroup of the three-label permutation group with two distinct nonidentity elements also contains the cyclic rotation, which violates the odd-depth condition. The square of a nonidentity element must be the identity, so that element is a reflection.

**Theorem 1.5 (The depth-three fixed-point obstruction).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/OctantAddressAction.depth_three_fixed_counts`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OctantAddressAction.depth_three_fixed_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The three-cycle fixes one of the sixty-four address words. An object permutation of order dividing three on eight objects fixes at least two of them, since the other objects lie in three-cycles. It therefore fixes at least four arrows when applied to both endpoints.

**Theorem 1.6 (One mirror as literal transpose).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/OctantAddressAction.mirror_transpose`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OctantAddressAction.mirror_transpose` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every reflection and every depth L there is an addressing in which that reflection exactly exchanges the two endpoints. Each reflection fixes two digit values, so its action fixes 2^L words. Literal transpose fixes the same number of diagonal arrows. All remaining words and arrows occur in two-element orbits, giving a bijection intertwining the actions.

**Theorem 1.7 (A designated literal transpose rules out the full group).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/OctantAddressAction.no_extension_of_transpose`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OctantAddressAction.no_extension_of_transpose` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At every positive depth, any addressing that makes a designated reflection a literal endpoint exchange cannot also make every coordinate permutation respect or reverse arrow composition. The literal exchange commutes with any common relabeling of the endpoints, including one followed by another exchange. A reflection and the cyclic rotation act in different orders on a suitable constant corner word.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantAddressAction.chart_split`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantAddressAction.depth_parity`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantAddressAction.depth_three_fixed_counts`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantAddressAction.mesh_coordinates_natural`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantAddressAction.mirror_transpose`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantAddressAction.no_extension_of_transpose`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantAddressAction.odd_subgroups`
- Dependency: [D5/S3/Geometry/UnitQuaternions/OctantEdgeSumFrame](OctantEdgeSumFrame.md)
- Dependency: [D5/S3/Geometry/UnitQuaternions/OctantSlotSymmetry](OctantSlotSymmetry.md)
