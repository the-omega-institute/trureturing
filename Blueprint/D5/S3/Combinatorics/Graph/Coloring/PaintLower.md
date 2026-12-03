# Lister's strategy for small cliques

## Abstract

Lister wins on the balanced bipartite join when k + 3 is at most m.

**Theorem 1.1 (Lister wins when the clique size is at least three below the side size).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/PaintLower.sikora_not_paintable`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/PaintLower.sikora_not_paintable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Witold Sikora (2026). *An Alon–Tarsi Analogue Of Ohba's Theorem*. URL: <https://arxiv.org/html/2611.37757v1>.

*Commentary.*

For all natural m and k with k + 3 at most m, the joined graph is not paintable with k + 2 tokens per vertex.

For the first k + 2 rounds Lister marks all remaining clique vertices and all survivors of previously chosen sides. On each untouched side Lister omits a different vertex on each round. Each untouched side has a vertex that is always marked. Before the last of these rounds is completed, touching every part would require at least k + 2 replies, so each mark is nonempty.

To survive k + 2 rounds Painter must touch every part exactly once. The vertex omitted on a side's unique chosen round then survives with one token. The two such vertices lie on opposite sides and are adjacent, so marking them together wins even if Painter has been using partial or empty replies.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/PaintLower.sikora_not_paintable`
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/PaintGame](PaintGame.md)
