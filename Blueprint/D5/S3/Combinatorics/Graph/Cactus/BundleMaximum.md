# Counting the maximizing bundle

## Abstract

If some block misses a vertex of maximum old rooted count, the native incidence tree supplies a nontrivial branch that can be moved there. In a maximizing graph every block therefore meets a common vertex.

**Definition 1.1 (A common block vertex).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.Center`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.Center` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A center lies in the vertex set of every native block.

**Definition 1.2 (A cactus with a common block vertex).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.IsBundle`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.IsBundle` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The bundle predicate asserts the existence of a center.

**Theorem 1.3 (A branch away from the chosen destination).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.exists_native_move`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.exists_native_move` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If a block misses r, there is a simple incidence path from the block to r. Its first ambient vertex is distinct from r and its first incidence edge supplies a cut whose trunk contains r.

**Theorem 1.4 (Strict improvement at a maximum rooted vertex).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.native_strict_at_root`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.native_strict_at_root` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a finite connected edge-set cactus, at a root of largest old rooted count that misses some block, there is a connected cactus on the same carrier with all the same cycle-length counts and strictly larger total and rooted counts.

**Theorem 1.5 (A vertex maximizing the rooted count).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.exists_maximum_root`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.exists_maximum_root` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite vertex type of a connected graph is nonempty, so its rooted counts have a maximum.

**Theorem 1.6 (Strict improvement without a center).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.native_strict_of_not_bundle`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.native_strict_of_not_bundle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ahmed Alghafri, Audace A. V. Dossou-Olory (2026). *Graphs with a given number of cut vertices and the fewest connected induced subgraphs*. DOI: [10.48550/arXiv.2612.00029](https://doi.org/10.48550/arXiv.2612.00029). URL: <https://arxiv.org/abs/2612.00029v1>.

*Commentary.*

A finite connected edge-set cactus with no center admits another graph on the same vertex type preserving connectivity, the cactus condition and the cycle-length counts, with larger total.

**Theorem 1.7 (An extremizer on the original carrier).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.exists_maximizing_bundle`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.exists_maximizing_bundle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Audace A. V. Dossou-Olory, Ahmed Alghafri, J. Léon Gnonlonfoun (2026). *Extremal cacti for the number of connected sets*. DOI: [10.48550/arXiv.2612.02504](https://doi.org/10.48550/arXiv.2612.02504). URL: <https://arxiv.org/abs/2612.02504v1>.

*Commentary.*

If the finite carrier admits a graph with the prescribed cycle parameters, a bundle attains the maximum among all such graphs. The cactus paper gives its bundle reduction for a positive number of cycles in §3, Parts 1–2. <https://arxiv.org/pdf/2612.02504v1> Here the same-carrier statement follows from the native incidence cut and the strict comparison at a vertex of maximum rooted count.

**Theorem 1.8 (Rooted count on a local graph).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.rooted_local`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.rooted_local` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An isomorphism from an induced carrier to a graph identifies its local rooted count with the full count through the corresponding vertex.

**Theorem 1.9 (Total count on a local graph).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.total_local`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.total_local` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An isomorphism from an induced carrier to a graph identifies the local total count with the full total count.

**Theorem 1.10 (Counts on the root singleton).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.singleton_counts`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.singleton_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The singleton contributes one rooted set and one total set.

**Theorem 1.11 (All connected sets of a cycle).**

$$\operatorname{total}\left(\operatorname{cycleGraph}\left(m + 3\right)\right) = 1 + 2 \cdot \operatorname{choose}\left(m + 3, 2\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.cycle_total` (`✓ std3`). ∎

*Citation.* Ahmed Alghafri, Audace A. V. Dossou-Olory (2026). *Graphs with a given number of cut vertices and the fewest connected induced subgraphs*. DOI: [10.48550/arXiv.2612.00029](https://doi.org/10.48550/arXiv.2612.00029). URL: <https://arxiv.org/abs/2612.00029v1>.

*Commentary.*

For the standard cycle of order k=m+3, §2.4, Lemma 8 gives k²−k+1 = 1+2·choose(k,2). The repository proof counts the proper positive arcs via its explicit equivalence: each length from 1 to k−1 has k starts, and the full cycle adds one.

**Theorem 1.12 (The rooted count of a cycle).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.cycle_rooted`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.cycle_rooted` (`✓ std3`). ∎

*Citation.* Ahmed Alghafri, Audace A. V. Dossou-Olory (2026). *Graphs with a given number of cut vertices and the fewest connected induced subgraphs*. DOI: [10.48550/arXiv.2612.00029](https://doi.org/10.48550/arXiv.2612.00029). URL: <https://arxiv.org/abs/2612.00029v1>.

*Commentary.*

For any vertex r of the standard cycle of order k=m+3, §2.4, Lemma 8 gives 1+choose(k,2) connected sets through r. The repository proof identifies the rooted sets with the singleton-marked cycle sets and applies their count.

**Theorem 1.13 (Connected sets of a complete graph).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.complete_connected_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.complete_connected_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An induced subset of a complete graph is connected exactly when it is nonempty.

**Theorem 1.14 (Connected sets of a bridge).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.edge_counts`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.edge_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the complete graph on two vertices the rooted count is two and the total count is three.

**Theorem 1.15 (Counts on induced blocks).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.block_counts`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.block_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a finite connected edge-set cactus with every cycle of length k ≥ 3, fix a vertex belonging to every block. Each cycle block has rooted count 1 + choose(k,2) at that vertex and total count 1 + 2·choose(k,2). A bridge has rooted count two and total count three.

**Theorem 1.16 (The unique noncentral block membership).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.existsUnique_block_at_vertex`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.existsUnique_block_at_vertex` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a centered connected cactus, every vertex distinct from the center belongs to exactly one native block.

**Definition 1.17 (The carrier of a partial bundle).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.parts`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.parts` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the center together with the vertex sets of the selected native blocks.

**Theorem 1.18 (The product and sum for a partial bundle).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.parts_counts`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.parts_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a finite centered cactus, the rooted count on a selected collection of blocks is the product of the block rooted counts. The root-avoiding count is the sum of the corresponding block counts.

**Theorem 1.19 (Counts for all blocks).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.bundle_counts`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.bundle_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ahmed Alghafri, Audace A. V. Dossou-Olory (2026). *Graphs with a given number of cut vertices and the fewest connected induced subgraphs*. DOI: [10.48550/arXiv.2612.00029](https://doi.org/10.48550/arXiv.2612.00029). URL: <https://arxiv.org/abs/2612.00029v1>.

*Commentary.*

Let G be a connected edge-set cactus on a finite vertex type, with d cycles all of length k ≥ 3 and e bridges. Suppose r belongs to every block. For q = choose(k,2), the rooted count at r is the product 2^e(1+q)^d. The total equals this rooted count plus the sum of counts avoiding r within each block, namely e+dq. This specializes the general bundle count in Lemma 6 (G1), using the cycle counts of Lemma 8.

**Definition 1.20 (The maximum value).**

$$\operatorname{maximumValue}\left(k, d, e\right) = 2^{e} \cdot (1 + \operatorname{choose}\left(k, 2\right))^{d} + e + d \cdot \operatorname{choose}\left(k, 2\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.maximumValue` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Audace A. V. Dossou-Olory, Ahmed Alghafri, J. Léon Gnonlonfoun (2026). *Extremal cacti for the number of connected sets*. DOI: [10.48550/arXiv.2612.02504](https://doi.org/10.48550/arXiv.2612.02504). URL: <https://arxiv.org/abs/2612.02504v1>.

*Commentary.*

For d cycles of length k and e bridges, the value is 2 to the power e times (1+choose(k,2)) to the power d, plus e and d times choose(k,2). The cactus paper gives this value as the common-length case of equation (2) in §3. <https://arxiv.org/pdf/2612.02504v1>

**Theorem 1.21 (Total count of the bundle).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.bundle_value`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.bundle_value` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ahmed Alghafri, Audace A. V. Dossou-Olory (2026). *Graphs with a given number of cut vertices and the fewest connected induced subgraphs*. DOI: [10.48550/arXiv.2612.00029](https://doi.org/10.48550/arXiv.2612.00029). URL: <https://arxiv.org/abs/2612.00029v1>.

*Commentary.*

Let G be a connected edge-set cactus on a finite vertex type V with exactly d cycles all of length k ≥ 3. Assume the order equation |V| = 1+e+d(k−1) and that G has a common block vertex. Its total connected induced-set count equals maximumValue k d e. This follows by inserting the cycle and bridge counts into Lemma 6 (G1).

**Theorem 1.22 (The bound and the center criterion).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.maximum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.maximum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ahmed Alghafri, Audace A. V. Dossou-Olory (2026). *Graphs with a given number of cut vertices and the fewest connected induced subgraphs*. DOI: [10.48550/arXiv.2612.00029](https://doi.org/10.48550/arXiv.2612.00029). URL: <https://arxiv.org/abs/2612.00029v1>.

*Commentary.*

Let G be a connected edge-set cactus on a finite vertex type V with exactly d cycles all of length k ≥ 3 and |V| = 1+e+d(k−1). Its total connected induced-set count is at most maximumValue k d e, and equality holds if and only if G has a common block vertex.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.Center`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.IsBundle`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.block_counts`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.bundle_counts`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.bundle_value`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.complete_connected_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.cycle_rooted`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.cycle_total`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.edge_counts`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.existsUnique_block_at_vertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.exists_maximizing_bundle`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.exists_maximum_root`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.exists_native_move`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.maximum`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.maximumValue`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.native_strict_at_root`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.native_strict_of_not_bundle`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.parts`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.parts_counts`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.rooted_local`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.singleton_counts`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/BundleMaximum.total_local`
- Dependency: [D5/S3/Combinatorics/Graph/Cactus/CycleGraft](CycleGraft.md)
- Dependency: [D5/S3/Combinatorics/Graph/Cactus/CycleIntervals](CycleIntervals.md)
- Dependency: [D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments](MarkedAttachments.md)
- Dependency: [D5/S3/Combinatorics/Graph/Cactus/NativeIncidence](NativeIncidence.md)
- Dependency: [D5/S3/Combinatorics/Graph/Cactus/Reattachment](Reattachment.md)
