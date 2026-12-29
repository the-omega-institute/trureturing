# The edge circling bound

## Abstract

Karo's common-endpoint condition can be met with at most the floor of 3k/2 marks.

**Theorem 1.1 (Marks with a common endpoint for each edge).**

$$\forall k \in \mathbb{N}, \forall E \in \operatorname{Finset}\left(\operatorname{Fin}\left(k\right) \times \operatorname{Fin}\left(k\right)\right), (\forall e \in E, \operatorname{fst}\left(e\right) < \operatorname{snd}\left(e\right)) \implies \forall m : \operatorname{Fin}\left(k\right) \times \operatorname{Fin}\left(k\right) \to \operatorname{Fin}\left(3\right), \exists C \in \operatorname{Finset}\left((\operatorname{Fin}\left(k\right) \times \operatorname{Fin}\left(k\right)) \times \operatorname{Fin}\left(3\right)\right), \operatorname{Valid}\left(E, m, C\right) \land 2 \cdot \operatorname{card}\left(C\right) \leq 3 \cdot k$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/KaroEdgeCirclingBound.result` (`✓ std3`). ∎

*Resolves.* `Problems/karo-edge-circling` (proved) by `D5/S3/Combinatorics/Graph/Coloring/KaroEdgeCirclingBound.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"karo-edge-circling","declaration_gid":"D5/S3/Combinatorics/Graph/Coloring/KaroEdgeCirclingBound.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Karo (2023). *Circle numbers on edges of a graph*. URL: <https://mathoverflow.net/questions/445695>.

*Commentary.*

For each natural number k, the graph is a finite set of strictly ascending pairs of vertices in Fin k. The missing-label function takes values in Fin 3 and the two labels present on an edge are the two values different from its missing label. A legal mark consists of an edge and a label present on it. Marks on incident edges make the corresponding labels visible at a vertex. The predicate Valid requires that every mark be legal and that each edge have a common endpoint at which both its labels are visible.

Choose a maximal matching among the edges missing label 2 and mark both labels on its edges. Extend to a maximal set in which every mark occupies its two endpoint-label slots and no slot is shared. At this stage each edge sees each of its labels at some endpoint.

Divide the unused slots that admit legal marks into the label-2 class and the class for labels 0 and 1. Fill the smaller class at a cost of at most one mark per slot. Edges carrying label 2 have one required label in each class. By saturation, one endpoint sees the label from the class left unfilled. That endpoint sees both labels after the repair. Edges missing label 2 keep their matching witnesses. Each mark before repair occupies two slots, and the repair costs at most half the unused usable slots.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/KaroEdgeCirclingBound.result`
