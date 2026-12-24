# Rooted homomorphisms on seven vertices

## Abstract

The root image determines the starting point of each arm.

**Theorem 1.1 (The attached-leaf tree).**

$$\operatorname{IsTree}\left(attachedLeaf\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HoffmanLondon/SevenVertices.attachedLeaf_isTree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The central vertex reaches every vertex and the six edges meet the connected tree criterion.

**Theorem 1.2 (Extending an arm).**

$$(V: Type*) [\operatorname{Finite}\left(V\right)] (H: \operatorname{SimpleGraph}\left(V\right)) (n: Nat) (v: V) [\operatorname{Fintype}\left(\operatorname{neighborSet}\left(H, v\right)\right)] \operatorname{card}\left(\operatorname{Arm}\left(H, n + 1, v\right)\right) = \sum_{w: \operatorname{neighborSet}\left(H, v\right)} \operatorname{card}\left(\operatorname{Arm}\left(H, n, w\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HoffmanLondon/SevenVertices.arm_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first edge chooses a neighbor. The remaining chain starts at that neighbor.

**Theorem 1.3 (The seven-vertex path).**

$$(V: Type*) [\operatorname{Fintype}\left(V\right)] (H: \operatorname{SimpleGraph}\left(V\right)) \operatorname{homCount}\left(\operatorname{pathGraph}\left(7\right), H\right) = \sum_{v: V} \operatorname{card}\left(\operatorname{Arm}\left(H, 6, v\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HoffmanLondon/SevenVertices.path_seven_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The root lies at an endpoint and the sole arm has six edges.

**Theorem 1.4 (The attached-leaf count).**

$$(V: Type*) [\operatorname{Fintype}\left(V\right)] (H: \operatorname{SimpleGraph}\left(V\right)) \operatorname{homCount}\left(attachedLeaf, H\right) = \sum_{v: V} \operatorname{card}\left(\operatorname{Arm}\left(H, 2, v\right)\right) \cdot \operatorname{card}\left(\operatorname{Arm}\left(H, 3, v\right)\right) \cdot \operatorname{card}\left(\operatorname{Arm}\left(H, 1, v\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HoffmanLondon/SevenVertices.attached_leaf_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The root is the third vertex of the six-vertex path. Its three arms have lengths two, three and one.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HoffmanLondon/SevenVertices.arm_succ`
- Truth anchor: `D5/S3/Combinatorics/Graph/HoffmanLondon/SevenVertices.attachedLeaf_isTree`
- Truth anchor: `D5/S3/Combinatorics/Graph/HoffmanLondon/SevenVertices.attached_leaf_count`
- Truth anchor: `D5/S3/Combinatorics/Graph/HoffmanLondon/SevenVertices.path_seven_count`
- Dependency: [D5/S3/Combinatorics/Graph/HoffmanLondon/HomCounts](HomCounts.md)
