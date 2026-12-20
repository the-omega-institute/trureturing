# The four order-seven homomorphism counts

## Abstract

Exact counts for the path and the attached-leaf tree on seven vertices.

The target B has branching numbers 27, 9 and 81. Its four depth classes contain 1, 27, 243 and 19683 vertices.

**Theorem 1.1 (The order of the branching tree).**

$$\operatorname{card}\left(BVertex\right) = 19954$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HoffmanLondon/SevenCounts.b_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Sum the sizes of the four depth classes.

**Theorem 1.2 (Neighbors by depth).**

$$\forall v \in BVertex,\; \forall d \in \operatorname{Fin}\left(4\right),\; \operatorname{card}\left(\{w: \operatorname{neighborSet}\left(B, v\right) \mid \operatorname{depth}\left(w\right) = d\}\right) = \operatorname{Q}\left(\operatorname{depth}\left(v\right), d\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HoffmanLondon/SevenCounts.b_neighbor_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In depth order, the rows of the neighbor matrix are (0, 27, 0, 0), (1, 0, 9, 0), (0, 1, 0, 81) and (0, 0, 1, 0). Each nonroot vertex has a unique parent.

**Theorem 1.3 (Path into the branching tree).**

$$\operatorname{homCount}\left(\operatorname{pathGraph}\left(7\right), B\right) = 13953510522$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HoffmanLondon/SevenCounts.hom_path_seven_b` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Apply the depth-class neighbor matrix six times to the all-ones vector. Weight the resulting entries by the class sizes and sum over the root image.

**Theorem 1.4 (Attached-leaf tree into the branching tree).**

$$\operatorname{homCount}\left(attachedLeaf, B\right) = 13953243708$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HoffmanLondon/SevenCounts.hom_attached_leaf_b` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiply the depth-class counts for arms of lengths two, three and one before summing over the root image.

**Theorem 1.5 (Path into the four-vertex path).**

$$\operatorname{homCount}\left(\operatorname{pathGraph}\left(7\right), \operatorname{pathGraph}\left(4\right)\right) = 68$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HoffmanLondon/SevenCounts.hom_path_seven_p4` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each endpoint has one interior neighbor, and each interior vertex has one endpoint neighbor and one interior neighbor. Both classes have size two.

**Theorem 1.6 (Attached-leaf tree into the four-vertex path).**

$$\operatorname{homCount}\left(attachedLeaf, \operatorname{pathGraph}\left(4\right)\right) = 72$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HoffmanLondon/SevenCounts.hom_attached_leaf_p4` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the same two-class matrix to compute the three arm counts and sum their products over the two root-image classes.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HoffmanLondon/SevenCounts.b_card`
- Truth anchor: `D5/S3/Combinatorics/Graph/HoffmanLondon/SevenCounts.b_neighbor_card`
- Truth anchor: `D5/S3/Combinatorics/Graph/HoffmanLondon/SevenCounts.hom_attached_leaf_b`
- Truth anchor: `D5/S3/Combinatorics/Graph/HoffmanLondon/SevenCounts.hom_attached_leaf_p4`
- Truth anchor: `D5/S3/Combinatorics/Graph/HoffmanLondon/SevenCounts.hom_path_seven_b`
- Truth anchor: `D5/S3/Combinatorics/Graph/HoffmanLondon/SevenCounts.hom_path_seven_p4`
- Dependency: [D5/S3/Combinatorics/Graph/HoffmanLondon/SevenVertices](SevenVertices.md)
