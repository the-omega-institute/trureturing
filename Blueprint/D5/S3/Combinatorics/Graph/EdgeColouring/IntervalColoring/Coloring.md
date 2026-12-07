# Interval edge colorings and matching capacity

## Abstract

An interval coloring on a finite labeled vertex set gives a lower bound on the internal edges of a color matching.

**Definition 1.1 (Vertices).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring.Vertex`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring.Vertex` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The vertices of an order-n graph have carrier Fin n.

**Definition 1.2 (Endpoint pairs).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring.Pair`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring.Pair` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Both coordinates belong to Fin n. Each included edge is stored with its smaller endpoint first.

**Definition 1.3 (The endpoints of a pair).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring.ends`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring.ends` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The finite endpoint set consists of the two coordinates.

**Definition 1.4 (The coloring carrier).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring.Coloring`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring.Coloring` (`✓ std3`).

*Citation.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The edge set consists of increasing endpoint pairs. On those pairs the color function has values from 1 through span and takes every such value. Equal-colored edges sharing a vertex coincide. At each vertex and every natural color the incident spectrum is exactly the half-open interval between the supplied endpoints. Equal endpoints allow an empty spectrum. This representation includes disconnected graphs and isolated vertices.

**Definition 1.5 (Initial palette truncation).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring.truncate`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring.truncate` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

For k ≤ span retain exactly the edges with colors at most k. Keep the vertex set and the start of each interval. Clip each stop at k + 1.

**Definition 1.6 (A color matching).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring.matching`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring.matching` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Filter the edge set by the given color.

**Definition 1.7 (Active vertices).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring.active`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring.active` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Take the union of the endpoint sets of the edges of the color matching.

**Theorem 1.8 (The active set and the spectrum).**

$$\forall n \in Nat,\; \forall s \in Nat,\; \forall G \in \mathrm{Coloring}\left(n, s\right),\; \forall v \in \mathrm{Vertex}\left(n\right),\; \forall t \in Nat,\; (v \in \mathrm{active}\left(G, t\right)) \Leftrightarrow ((\mathrm{first}\left(G, v\right) \le t) \land (t < \mathrm{stop}\left(G, v\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring.mem_active` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

A vertex is active at a color exactly when the color lies in its half-open interval.

**Theorem 1.9 (Counting the matching endpoints).**

$$\forall n \in Nat,\; \forall s \in Nat,\; \forall G \in \mathrm{Coloring}\left(n, s\right),\; \forall t \in Nat,\; \mathrm{card}\left(\mathrm{active}\left(G, t\right)\right) = 2 \cdot \mathrm{card}\left(\mathrm{matching}\left(G, t\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring.active_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The endpoint sets in a color matching are pairwise disjoint and every edge has two endpoints. The active set has twice as many vertices as the matching has edges.

**Definition 1.10 (Internal edges).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring.inside`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring.inside` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

An edge is internal to S when both endpoints belong to S.

**Theorem 1.11 (A single triangular contribution).**

$$\forall n \in Nat,\; \forall s \in Nat,\; \forall G \in \mathrm{Coloring}\left(n, s\right),\; \forall t \in Nat,\; \forall x \in Nat,\; \forall y \in Nat,\; \forall b \in Nat,\; \forall S \in \mathrm{Finset}\left(\mathrm{Vertex}\left(n\right)\right),\; ((\mathrm{card}\left(S\right) = 2 \cdot b) \land (\mathrm{card}\left(\mathrm{sdiff}\left(S, \mathrm{active}\left(G, t\right)\right)\right) + \mathrm{card}\left(\mathrm{sdiff}\left(\mathrm{active}\left(G, t\right), S\right)\right) \le 2 \cdot \mathrm{max}\left(x - y, y - x\right))) \Rightarrow (\mathrm{weight}\left(x, b, y\right) \le \mathrm{Int}\left(\mathrm{card}\left(\mathrm{inside}\left(S, \mathrm{matching}\left(G, t\right)\right)\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring.weight_le_internal` (`✓ std3`). ∎

*Citation.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

For a set S of 2b vertices and a color t, assume the symmetric difference of S and the active vertices of t has size at most 2|x − y|. Each non-internal matching edge uses a distinct active vertex outside S. The weight at x with step b and coordinate y is then at most the number of internal edges of color t.

**Theorem 1.12 (The sum of the triangular contributions).**

$$\forall n \in Nat,\; \forall s \in Nat,\; \forall G \in \mathrm{Coloring}\left(n, s\right),\; \forall coord \in \mathrm{Fin}\left(s\right) \to Nat,\; \forall x \in Nat,\; \forall b \in Nat,\; \forall S \in \mathrm{Finset}\left(\mathrm{Vertex}\left(n\right)\right),\; ((\mathrm{card}\left(S\right) = 2 \cdot b) \land (\forall t \in \mathrm{Fin}\left(s\right),\; \mathrm{card}\left(\mathrm{sdiff}\left(S, \mathrm{active}\left(G, \mathrm{val}\left(t\right) + 1\right)\right)\right) + \mathrm{card}\left(\mathrm{sdiff}\left(\mathrm{active}\left(G, \mathrm{val}\left(t\right) + 1\right), S\right)\right) \le 2 \cdot \mathrm{max}\left(x - coord\left(t\right), coord\left(t\right) - x\right))) \Rightarrow (\sum_{t:\mathrm{Fin}\left(s\right)} (\mathrm{weight}\left(x, b, coord\left(t\right)\right)) \le \mathrm{Int}\left(b\right) \cdot \left(2 \cdot \mathrm{Int}\left(b\right) - 1\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring.sum_weight_le_cap` (`✓ std3`). ∎

*Citation.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Apply the symmetric-difference estimate at each color t + 1 indexed by Fin span, with coordinate coord(t). For a set S of size 2b, disjoint color classes partition its internal edges. Simplicity bounds their number by b(2b − 1), which also bounds the sum of the weights.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring.Coloring`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring.Pair`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring.Vertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring.active`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring.active_card`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring.ends`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring.inside`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring.matching`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring.mem_active`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring.sum_weight_le_cap`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring.truncate`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring.weight_le_internal`
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential](Potential.md)
