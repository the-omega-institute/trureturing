# An eventually Hoffman–London target

## Abstract

A single finite target gives a strict order-seven violation and path minimization at every order from 115 onward.

Let t = 39908 and M = 5t⁷. The target H is the disjoint union of M copies of B and a blowup of the four-vertex path. Each path vertex is replaced by an independent set of t vertices, with all edges between adjacent fibers.

**Theorem 1.1 (Counting maps into the target).**

$$\forall V \in Type*,\; [\operatorname{Finite}\left(V\right)] \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \operatorname{Connected}\left(G\right) \Rightarrow \operatorname{homCount}\left(G, problem62Target\right) = problem62Copies \cdot \operatorname{homCount}\left(G, B\right) + problem62Scale^{\operatorname{card}\left(V\right)} \cdot \operatorname{homCount}\left(G, \operatorname{pathGraph}\left(4\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HoffmanLondon/Problem62Assembly.problem62Target_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a connected finite source, the two summands contribute M times the count into B and t raised to the source order times the count into the four-vertex path.

**Theorem 1.2 (The order-seven gap).**

$$\operatorname{homCount}\left(\operatorname{pathGraph}\left(7\right), problem62Target\right) = \operatorname{homCount}\left(attachedLeaf, problem62Target\right) + 1334066 \cdot problem62Scale^{7}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HoffmanLondon/Problem62Assembly.problem62Target_seven_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The path gains 266814 maps per copy of B and loses four base maps to the four-vertex path. The difference is 266814M − 4t⁷ = 1334066t⁷.

**Theorem 1.3 (The path fails to minimize at order seven).**

$$\operatorname{homCount}\left(attachedLeaf, problem62Target\right) < \operatorname{homCount}\left(\operatorname{pathGraph}\left(7\right), problem62Target\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HoffmanLondon/Problem62Assembly.problem62Target_seven_violation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The competing tree attaches one leaf to the third vertex of the six-vertex path.

**Theorem 1.4 (The path minimizes at every order at least 115).**

$$\forall n \in Nat,\; 115 \le n \Rightarrow \left(\forall T \in \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{IsTree}\left(T\right) \Rightarrow \operatorname{homCount}\left(\operatorname{pathGraph}\left(n\right), problem62Target\right) \le \operatorname{homCount}\left(T, problem62Target\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HoffmanLondon/Problem62Assembly.problem62Target_eventual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A tree isomorphic to the path gives the same count. Every other tree has at least one extra map into the four-vertex path. Its blowup contribution exceeds all maps from the source path into the M copies of B, since M × 19954ⁿ < 39908ⁿ for n ≥ 115.

**Theorem 1.5 (Galvin et al., Problem 6.2).**

$$\exists V \in Type,\; \exists h \in \operatorname{Finite}\left(V\right),\; \exists H \in \operatorname{SimpleGraph}\left(V\right),\; \exists alpha \in Nat,\; \exists beta \in Nat,\; alpha < beta \land \left(\left(\exists T \in \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(alpha\right)\right),\; \operatorname{IsTree}\left(T\right) \land \operatorname{homCount}\left(T, H\right) < \operatorname{homCount}\left(\operatorname{pathGraph}\left(alpha\right), H\right)\right) \land \left(\forall n \in Nat,\; beta \le n \Rightarrow \left(\forall T \in \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{IsTree}\left(T\right) \Rightarrow \operatorname{homCount}\left(\operatorname{pathGraph}\left(n\right), H\right) \le \operatorname{homCount}\left(T, H\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HoffmanLondon/Problem62Assembly.problem62` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The witnesses are the target H above and the cutoffs alpha = 7 and beta = 115. Each tree of order n can be labeled by Fin n. Relabeling preserves the homomorphism count. The path belongs to that tree family at every order under consideration, so the universal lower bound states that the path attains the minimum.

[Galvin, Marmorino, McMillon, Nir and Redlich, Problem 6.2](https://arxiv.org/html/2512.23828v1#S6.Thmtheorem2)

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HoffmanLondon/Problem62Assembly.problem62`
- Truth anchor: `D5/S3/Combinatorics/Graph/HoffmanLondon/Problem62Assembly.problem62Target_count`
- Truth anchor: `D5/S3/Combinatorics/Graph/HoffmanLondon/Problem62Assembly.problem62Target_eventual`
- Truth anchor: `D5/S3/Combinatorics/Graph/HoffmanLondon/Problem62Assembly.problem62Target_seven_gap`
- Truth anchor: `D5/S3/Combinatorics/Graph/HoffmanLondon/Problem62Assembly.problem62Target_seven_violation`
- Dependency: [D5/S3/Combinatorics/Graph/HoffmanLondon/PathFourExtremal](PathFourExtremal.md)
- Dependency: [D5/S3/Combinatorics/Graph/HoffmanLondon/SevenCounts](SevenCounts.md)
