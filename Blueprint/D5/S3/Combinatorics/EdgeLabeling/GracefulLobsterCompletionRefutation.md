# Same-span graceful lobster completion

## Abstract

The once-subdivided three-edge star has a Barrientos–Krop labeling of span seven whose minimum label-preserving graceful completion span is eight.

**Definition 1.1 (The six-edge lobster).**

Lean statement: `D5/S3/Combinatorics/EdgeLabeling/GracefulLobsterCompletionRefutation.witness`

*Formalization.* `D5/S3/Combinatorics/EdgeLabeling/GracefulLobsterCompletionRefutation.witness` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Christian Barrientos and Elliot Krop (2016). *Improved Bounds for Relaxed Graceful Trees*. DOI: [10.48550/arXiv.1402.0196](https://doi.org/10.48550/arXiv.1402.0196). URL: <https://arxiv.org/abs/1402.0196v3>.

*Commentary.*

Subdivide each edge of the three-edge star once. Vertex 2 is the hub, and the three arms from the hub have midpoint and leaf pairs (1, 0), (3, 5), and (4, 6). The diameter path 0, 1, 2, 4, 6 has length four. Every vertex lies within distance two of vertex 2. Root the tree at 0.

**Definition 1.2 (The left-layered labels).**

Lean statement: `D5/S3/Combinatorics/EdgeLabeling/GracefulLobsterCompletionRefutation.label`

*Formalization.* `D5/S3/Combinatorics/EdgeLabeling/GracefulLobsterCompletionRefutation.label` (`✓ std3`).

*Citation.* Christian Barrientos and Elliot Krop (2016). *Improved Bounds for Relaxed Graceful Trees*. DOI: [10.48550/arXiv.1402.0196](https://doi.org/10.48550/arXiv.1402.0196). URL: <https://arxiv.org/abs/1402.0196v3>.

*Commentary.*

The ordered levels are (0), (1), (2), (3, 4), and (5, 6). Midpoints 3 and 4 have equal descendant height and degree. Their leaves inherit their order. Only the last level has positive excess. Its two leaves have different parents, and the left parent has one vertex to its right.

For d = 4, the even-level bases add the sizes and excesses of preceding even levels from the bottom up. Their total B is five. The odd intervals come from the size and excess sums from level one downward, starting at B. Read each even level in descending label order and each odd level in ascending order. The labels are (4), (5), (3), (6, 7), and (1, 0). The six differences are 1, 2, 3, 4, 5, and 7. The largest label equals the lobster bound (3m − d)/2 = 7.

**Definition 1.3 (A label-preserving graceful supertree).**

Lean statement: `D5/S3/Combinatorics/EdgeLabeling/GracefulLobsterCompletionRefutation.Completion`

*Formalization.* `D5/S3/Combinatorics/EdgeLabeling/GracefulLobsterCompletionRefutation.Completion` (`✓ std3`).

*Citation.* Obinna Okechukwu (2026). *Graceful supertrees with at most 2m − diam(T) edges*. DOI: [10.48550/arXiv.2611.01340](https://doi.org/10.48550/arXiv.2611.01340). URL: <https://arxiv.org/abs/2611.01340v1>.

*Commentary.*

Completion(R) asks for a tree G with m edges, a bijection from its vertices to the integers 0 through m with distinct absolute edge differences, and an embedding of the given lobster preserving its edges and labels. Every host label must be at most R. A graceful host is finite because its labels form a bijection with Fin (m + 1).

**Definition 1.4 (Completion within the same interval).**

Lean statement: `D5/S3/Combinatorics/EdgeLabeling/GracefulLobsterCompletionRefutation.claim`

*Formalization.* `D5/S3/Combinatorics/EdgeLabeling/GracefulLobsterCompletionRefutation.claim` (`✓ std3`).

*Citation.* Obinna Okechukwu (2026). *Graceful supertrees with at most 2m − diam(T) edges*. DOI: [10.48550/arXiv.2611.01340](https://doi.org/10.48550/arXiv.2611.01340). URL: <https://arxiv.org/abs/2611.01340v1>.

*Commentary.*

The proposition asks whether this particular Barrientos–Krop labeling extends gracefully within the interval [0, 7]. Any finite host can be represented at universe zero via the bijection to its labels.

**Theorem 1.5 (A counterexample to same-span completion).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/GracefulLobsterCompletionRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/okechukwu-2026-same-span-graceful-lobster-completion` (refuted) by `D5/S3/Combinatorics/EdgeLabeling/GracefulLobsterCompletionRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"okechukwu-2026-same-span-graceful-lobster-completion","declaration_gid":"D5/S3/Combinatorics/EdgeLabeling/GracefulLobsterCompletionRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Obinna Okechukwu (2026). *Graceful supertrees with at most 2m − diam(T) edges*. DOI: [10.48550/arXiv.2611.01340](https://doi.org/10.48550/arXiv.2611.01340). URL: <https://arxiv.org/abs/2611.01340v1>.

*Commentary.*

A graceful host has at least six edges and uses each positive difference up to its edge count. A difference-six edge inside [0, 7] must join labels 0 and 6, or 1 and 7. These vertices are already present, and injectivity fixes their identities. The first edge would close the cycle 0, 7, 3, 6, 0, and the second would close 1, 6, 3, 7, 1. Both contradict acyclicity.

**Theorem 1.6 (Minimum completion span eight for the same labels).**

Lean statement: `D5/S3/Combinatorics/EdgeLabeling/GracefulLobsterCompletionRefutation.minimum_span`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/GracefulLobsterCompletionRefutation.minimum_span` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Obinna Okechukwu (2026). *Graceful supertrees with at most 2m − diam(T) edges*. DOI: [10.48550/arXiv.2611.01340](https://doi.org/10.48550/arXiv.2611.01340). URL: <https://arxiv.org/abs/2611.01340v1>.

*Commentary.*

Keep the same six edges and extend the leaf labeled 0 by a path through two new vertices labeled 8 and 2. The new differences are eight and six. The enlarged tree uses each of the labels 0 through 8 and each of the positive differences 1 through 8. Every span below eight is bounded by seven and is therefore excluded by the same obstruction.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/GracefulLobsterCompletionRefutation.Completion`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/GracefulLobsterCompletionRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/GracefulLobsterCompletionRefutation.label`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/GracefulLobsterCompletionRefutation.minimum_span`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/GracefulLobsterCompletionRefutation.result`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/GracefulLobsterCompletionRefutation.witness`
- Dependency: [D5/S3/Combinatorics/Graph/Distances/TreeTransmission](../Graph/Distances/TreeTransmission.md)
