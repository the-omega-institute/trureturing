# An eventually Hoffman–London target

## Abstract

A single finite target gives a strict order-seven violation and path minimization at every order from 115 onward.

Let t = 39908 and M = 5t⁷. The target H is the disjoint union of M copies of B and a blowup of the four-vertex path. Each path vertex is replaced by an independent set of t vertices, with all edges between adjacent fibers.

**Theorem 1.1 (The order of the branching tree).**

$$\operatorname{card}\left(BVertex\right) = 19954$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HoffmanLondon/Problem62Assembly.b_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The branching numbers 27, 9 and 81 give four depth classes of sizes 1, 27, 243 and 19683.

**Theorem 1.2 (Counting maps into the target).**

$$\forall V \in Type*,\; [\operatorname{Finite}\left(V\right)] \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \operatorname{Connected}\left(G\right) \Rightarrow \operatorname{homCount}\left(G, problem62Target\right) = problem62Copies \cdot \operatorname{homCount}\left(G, B\right) + problem62Scale^{\operatorname{card}\left(V\right)} \cdot \operatorname{homCount}\left(G, \operatorname{pathGraph}\left(4\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HoffmanLondon/Problem62Assembly.problem62Target_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a connected finite source, the two summands contribute M times the count into B and t raised to the source order times the count into the four-vertex path.

**Theorem 1.3 (The order-seven gap).**

$$\operatorname{homCount}\left(\operatorname{pathGraph}\left(7\right), problem62Target\right) = \operatorname{homCount}\left(attachedLeaf, problem62Target\right) + 1334066 \cdot problem62Scale^{7}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HoffmanLondon/Problem62Assembly.problem62Target_seven_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For B, the depth-class neighbor matrix has rows (0, 27, 0, 0), (1, 0, 9, 0), (0, 1, 0, 81) and (0, 0, 1, 0). For the four-vertex path, the endpoint and interior classes give rows (0, 1) and (1, 1). Apply each matrix to the all-ones vector to count rooted arms. The source path uses a single six-edge arm. The attached-leaf tree uses the product of the counts for arms of lengths two, three and one. Sum over root images with the corresponding class sizes.

The two counts into B are 13953510522 for the path and 13953243708 for the attached-leaf tree. The counts into the four-vertex path are 68 and 72, respectively. The difference is 266814M − 4t⁷ = 1334066t⁷.

**Theorem 1.4 (The path fails to minimize at order seven).**

$$\operatorname{homCount}\left(attachedLeaf, problem62Target\right) < \operatorname{homCount}\left(\operatorname{pathGraph}\left(7\right), problem62Target\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HoffmanLondon/Problem62Assembly.problem62Target_seven_violation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The competing tree attaches one leaf to the third vertex of the six-vertex path.

**Theorem 1.5 (The path minimizes at every order at least 115).**

$$\forall n \in Nat,\; 115 \le n \Rightarrow \left(\forall T \in \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{IsTree}\left(T\right) \Rightarrow \operatorname{homCount}\left(\operatorname{pathGraph}\left(n\right), problem62Target\right) \le \operatorname{homCount}\left(T, problem62Target\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HoffmanLondon/Problem62Assembly.problem62Target_eventual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A tree isomorphic to the path gives the same count. Every other tree has at least one extra map into the four-vertex path. Its blowup contribution exceeds all maps from the source path into the M copies of B, since M × 19954ⁿ < 39908ⁿ for n ≥ 115.

**Theorem 1.6 (Galvin et al., Problem 6.2).**

$$\exists V \in Type,\; \exists h \in \operatorname{Finite}\left(V\right),\; \exists H \in \operatorname{SimpleGraph}\left(V\right),\; \exists alpha \in Nat,\; \exists beta \in Nat,\; alpha < beta \land \left(\left(\exists T \in \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(alpha\right)\right),\; \operatorname{IsTree}\left(T\right) \land \operatorname{homCount}\left(T, H\right) < \operatorname{homCount}\left(\operatorname{pathGraph}\left(alpha\right), H\right)\right) \land \left(\forall n \in Nat,\; beta \le n \Rightarrow \left(\forall T \in \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{IsTree}\left(T\right) \Rightarrow \operatorname{homCount}\left(\operatorname{pathGraph}\left(n\right), H\right) \le \operatorname{homCount}\left(T, H\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HoffmanLondon/Problem62Assembly.problem62` (`✓ std3`). ∎

*Resolves.* `Problems/galvin-et-al-hoffman-london-problem-6-2` (proved) by `D5/S3/Combinatorics/Graph/HoffmanLondon/Problem62Assembly.problem62`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"galvin-et-al-hoffman-london-problem-6-2","declaration_gid":"D5/S3/Combinatorics/Graph/HoffmanLondon/Problem62Assembly.problem62","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* David Galvin, Phillip Marmorino, Emily McMillon, JD Nir, and Amanda Redlich (2026). *Hoffman-London graphs: When paths minimize H-colorings among trees*. DOI: [10.48550/arXiv.2512.23828](https://doi.org/10.48550/arXiv.2512.23828). URL: <https://arxiv.org/abs/2512.23828v1>.

*Commentary.*

The witnesses are the target H above and the cutoffs alpha = 7 and beta = 115. Each tree of order n can be labeled by Fin n. Relabeling preserves the homomorphism count. The path belongs to that tree family at every order under consideration, so the universal lower bound states that the path attains the minimum.

[Galvin, Marmorino, McMillon, Nir and Redlich, Problem 6.2, PDF p. 30](https://arxiv.org/pdf/2512.23828v1#page=30)

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HoffmanLondon/Problem62Assembly.b_card`
- Truth anchor: `D5/S3/Combinatorics/Graph/HoffmanLondon/Problem62Assembly.problem62`
- Truth anchor: `D5/S3/Combinatorics/Graph/HoffmanLondon/Problem62Assembly.problem62Target_count`
- Truth anchor: `D5/S3/Combinatorics/Graph/HoffmanLondon/Problem62Assembly.problem62Target_eventual`
- Truth anchor: `D5/S3/Combinatorics/Graph/HoffmanLondon/Problem62Assembly.problem62Target_seven_gap`
- Truth anchor: `D5/S3/Combinatorics/Graph/HoffmanLondon/Problem62Assembly.problem62Target_seven_violation`
- Dependency: [D5/S3/Combinatorics/Graph/HoffmanLondon/PathFourExtremal](PathFourExtremal.md)
- Dependency: [D5/S3/Combinatorics/Graph/HoffmanLondon/SevenVertices](SevenVertices.md)
