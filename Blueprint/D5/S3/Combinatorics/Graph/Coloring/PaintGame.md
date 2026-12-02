# The multipartite game model

## Abstract

Finite complete multipartite painting games and their paint number.

For part sizes a indexed by Fin r, a vertex is a pair (i, v) with v in Fin (a i). Distinct parts are completely joined and each part is independent. The graph is Mathlib's completeMultipartiteGraph on the types Fin (a i).

For positive m and nonnegative k, sikoraParts gives size m to the first two parts and size one to each of the remaining k parts. This is the complete bipartite graph with two sides of size m joined to a k-vertex clique. With k = 0 it is just the complete bipartite graph.

**Theorem 1.1 (Legal replies are independent subsets of the mark).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/PaintGame.legalReply_iff_independent`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/PaintGame.legalReply_iff_independent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Witold Sikora (2026). *An Alon–Tarsi Analogue Of Ohba's Theorem*. URL: <https://arxiv.org/html/2611.37757v1>.

*Commentary.*

For every finite part-size vector and all finite sets M and P of vertices, P is a legal reply to M exactly when P is a subset of M and is independent in the complete multipartite graph.

Lister marks a nonempty set of unpainted vertices and deducts one token from each. Painter may paint any independent subset of the mark, including the empty set. After the reply, every remaining vertex must have positive tokens. A vertex painted on its last token is safe, and an empty remaining set is a win. The sum of remaining tokens decreases on every round from a safe position.

**Theorem 1.2 (The target budget is the chromatic lower bound).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/PaintGame.sikora_paintable_iff_paintNumber_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/PaintGame.sikora_paintable_iff_paintNumber_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Witold Sikora (2026). *An Alon–Tarsi Analogue Of Ohba's Theorem*. URL: <https://arxiv.org/html/2611.37757v1>.

*Commentary.*

For all natural m and k with m positive, the joined graph is paintable with k + 2 tokens per vertex if and only if its paint number equals k + 2. The paint number is the least winning uniform budget. Each of the k + 2 parts is occupied initially, and marking every remaining vertex each round forces at least one round per occupied part.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/PaintGame.legalReply_iff_independent`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/PaintGame.sikora_paintable_iff_paintNumber_eq`
