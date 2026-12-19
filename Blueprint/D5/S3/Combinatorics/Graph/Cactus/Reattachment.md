# Strict branch reattachment

## Abstract

Move one side of a one-vertex separation from a to a vertex r on the trunk. The comparison records both the total count and the count through the destination.

**Definition 1.1 (Total connected-set count).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.total`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/Reattachment.total` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Count all nonempty connected induced vertex sets contained in the allowed vertex set. The default allowed set is the entire carrier.

**Definition 1.2 (Rooted connected-set count).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.rooted`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/Reattachment.rooted` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Count the connected induced sets through a prescribed vertex and contained in the allowed set. The default allowed set is the entire carrier.

**Definition 1.3 (Two-vertex connected-set count).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.joint`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/Reattachment.joint` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Count the connected induced sets within a prescribed allowed set that contain both designated vertices.

**Definition 1.4 (The moved branch carrier).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.movedSide`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/Reattachment.movedSide` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Apply the vertex swap exchanging the old root and destination to the original branch vertex set.

**Definition 1.5 (Reattaching a branch).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.move`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/Reattachment.move` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

On the same vertex type retain the induced trunk edges and take the image of the branch edges under the swap of the old and new roots.

**Theorem 1.6 (The moved pieces still cover).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.move_cover`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/Reattachment.move_cover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose OneCut G a L R, L ∪ R is the entire vertex type, and r belongs to L. After moving the branch from a to r, L and movedSide a r R still cover the entire vertex type.

**Theorem 1.7 (The new one-vertex separation).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.move_cut`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/Reattachment.move_cut` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose OneCut G a L R and r belongs to L. The graph move G a r L R has a one-vertex separation at r with sides L and movedSide a r R.

**Definition 1.8 (The trunk isomorphism).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.move_leftIso`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/Reattachment.move_leftIso` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Suppose OneCut G a L R and r belongs to L. The identity on the trunk vertices identifies the original graph induced on L with the moved graph induced on L.

**Definition 1.9 (The branch isomorphism).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.move_rightIso`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/Reattachment.move_rightIso` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Suppose OneCut G a L R and r belongs to L. The swap of a and r identifies G induced on R with the moved graph induced on movedSide a r R.

**Theorem 1.10 (Whole-graph invariants).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.move_preserves`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/Reattachment.move_preserves` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let G have a finite vertex type and suppose OneCut G a L R, L ∪ R is the entire vertex type, and r belongs to L. For H = move G a r L R, G is connected iff H is connected, G is an edge-set cactus iff H is an edge-set cactus, and for every k the numbers of length-k cycle edge sets in G and H agree.

**Theorem 1.11 (Transport of marked counts).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.marked_iso`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/Reattachment.marked_iso` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An isomorphism of the induced allowed carriers preserves the count for the mark set transported by the isomorphism.

**Theorem 1.12 (Transport of total counts).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.total_iso`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/Reattachment.total_iso` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An isomorphism of the two induced carriers preserves their total connected-set counts.

**Theorem 1.13 (Transport of rooted counts).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.rooted_iso`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/Reattachment.rooted_iso` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An isomorphism of the two induced carriers preserves the rooted count at corresponding vertices.

**Theorem 1.14 (Rooted product across a cut).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.rooted_mul`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/Reattachment.rooted_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ahmed Alghafri, Audace A. V. Dossou-Olory (2026). *Graphs with a given number of cut vertices and the fewest connected induced subgraphs*. DOI: [10.48550/arXiv.2612.00029](https://doi.org/10.48550/arXiv.2612.00029). URL: <https://arxiv.org/abs/2612.00029v1>.

*Commentary.*

Under OneCut G a L R, the rooted count at a on L ∪ R is the product of the rooted counts at a on L and R. Lean uses Nat.card for these families, with no finiteness hypothesis on the vertex type. For finite connected sides, Lemma 6(b) and (G1) in §2.3 give this formula with {a} as the connected singleton core and the two sides as connected rooted pieces in the sense of §2.1. The repository proof under OneCut alone restricts each rooted set to both sides and takes unions as the inverse, so disconnected sides are allowed.

**Theorem 1.15 (Count through a trunk vertex).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.rooted_add`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/Reattachment.rooted_add` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The count through r is the trunk count at r plus the product of the branch rooted excess and the trunk count through both the cut vertex and r.

**Theorem 1.16 (Two marks give a strict loss).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.joint_lt_rooted`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/Reattachment.joint_lt_rooted` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite carrier and distinct roots with the first root in L, the family containing both marks injects into the first rooted family. The first singleton lies outside the image.

**Theorem 1.17 (A nontrivial rooted piece).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.one_lt_rooted`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/Reattachment.one_lt_rooted` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a connected induced piece with another vertex, the root singleton and the full piece are distinct rooted sets.

**Theorem 1.18 (The three reattachment identities).**

$$(\operatorname{total}\left(H\right) + v \cdot x = \operatorname{total}\left(G\right) + v \cdot y) \land (\operatorname{rooted}\left(H, r\right) = (v + 1) \cdot y) \land (\operatorname{rooted}\left(G, r\right) = y + v \cdot z)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/Reattachment.move_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ahmed Alghafri, Audace A. V. Dossou-Olory (2026). *Graphs with a given number of cut vertices and the fewest connected induced subgraphs*. DOI: [10.48550/arXiv.2612.00029](https://doi.org/10.48550/arXiv.2612.00029). URL: <https://arxiv.org/abs/2612.00029v1>.

*Commentary.*

Let G have a finite vertex type and suppose OneCut G a L R, L ∪ R is the entire vertex type, and r belongs to L. Write H = move G a r L R, x = rooted G a L, y = rooted G r L, z = joint G a r L, and v = rooted G a R − 1. Under these same hypotheses the new total plus vx equals the old total plus vy, the new rooted count at r is (v+1)y, and the old rooted count at r is y+vz. Lemma 32 in §6.2 gives the total-count comparison for a connected trunk, a connected rooted branch, and distinct attachment vertices a and r. The repository derives the comparison by applying the total-count formula at both cuts and identifying the two trunk counts and the two branch counts.

**Theorem 1.19 (Strict improvement at the destination).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.move_strict`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/Reattachment.move_strict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ahmed Alghafri, Audace A. V. Dossou-Olory (2026). *Graphs with a given number of cut vertices and the fewest connected induced subgraphs*. DOI: [10.48550/arXiv.2612.00029](https://doi.org/10.48550/arXiv.2612.00029). URL: <https://arxiv.org/abs/2612.00029v1>.

*Commentary.*

Let G have a finite vertex type and suppose OneCut G a L R, L ∪ R is the entire vertex type, and r belongs to L. If a and r are distinct, rooted G a R > 1, and the old rooted count through r is at least the one through a on the full graph, then H = move G a r L R strictly increases both the total count and the rooted count through r.

**Theorem 1.20 (The rooted gain).**

$$\operatorname{rooted}\left(H, r\right) - \operatorname{rooted}\left(G, r\right) = v \cdot (y - z)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/Reattachment.reattachment_rooted_gain` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let G have a finite vertex type and suppose OneCut G a L R, L ∪ R is the entire vertex type, and r belongs to L. Write H = move G a r L R, y = rooted G r L, z = joint G a r L, and v = rooted G a R − 1. The new rooted count through r minus the old rooted count through r is v(y−z). Both differences are natural-number subtraction.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.joint`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.joint_lt_rooted`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.marked_iso`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.move`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.move_counts`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.move_cover`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.move_cut`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.move_leftIso`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.move_preserves`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.move_rightIso`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.move_strict`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.movedSide`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.one_lt_rooted`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.reattachment_rooted_gain`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.rooted`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.rooted_add`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.rooted_iso`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.rooted_mul`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.total`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/Reattachment.total_iso`
- Dependency: [D5/S3/Combinatorics/Graph/Cactus/CycleEdgeFamilies](CycleEdgeFamilies.md)
- Dependency: [D5/S3/Combinatorics/Graph/Cactus/CycleGraft](CycleGraft.md)
- Dependency: [D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments](MarkedAttachments.md)
