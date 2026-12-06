# An interval edge coloring on fifteen vertices

## Abstract

Each chosen simple edge has one color, and the full incident spectrum at a vertex is a half-open interval.

**Definition 1.1 (Vertices).**

$$Vertex = \mathrm{Fin}\left(15\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Coloring15.Vertex` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The vertex carrier is Fin 15.

**Definition 1.2 (Ordered endpoint pairs).**

$$Pair = \mathrm{Prod}\left(Vertex, Vertex\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Coloring15.Pair` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

An edge is stored with its smaller endpoint first. Both coordinates lie in Fin 15.

**Definition 1.3 (Endpoints of a pair).**

$$\forall e \in Pair,\; \mathrm{ends}\left(e\right) = \{\mathrm{fst}\left(e\right), \mathrm{snd}\left(e\right)\}$$

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Coloring15.ends` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The finite endpoint set is the pair of its first and second coordinates.

**Definition 1.4 (An interval edge coloring).**

$$\mathrm{type}\left(Coloring\right) = \left(\mathrm{Nat} \to Type\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Coloring15.Coloring` (`✓ std3`).

*Citation.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

For span s, the finite edge set consists of strictly increasing pairs. The color function takes values from 1 through s on those edges. Two incident edges of equal color coincide, and every color in the palette occurs. For each vertex v and every natural t, an incident edge of color t exists exactly when first(v) ≤ t < stop(v). The interval may be empty. The model admits disconnected graphs and isolated vertices.

**Definition 1.5 (Initial palette truncation).**

$$\forall s \in \mathrm{Nat},\; \forall G \in \mathrm{Coloring}\left(s\right),\; \forall k \in \mathrm{Nat},\; \forall h \in k \le s,\; \mathrm{type}\left(\mathrm{truncate}\left(G, k, h\right)\right) = \mathrm{Coloring}\left(k\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Coloring15.truncate` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The edge set keeps precisely the edges of color at most k, where k ≤ s. The vertex carrier and the lower endpoint stay fixed. The upper endpoint becomes the minimum of its old value and k + 1.

**Definition 1.6 (A color class).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Coloring15.matching`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Coloring15.matching` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The class consists of edges whose color is t.

**Definition 1.7 (Active vertices of a color).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Coloring15.active`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Coloring15.active` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Take the finite union of endpoint sets over the matching of color t.

**Theorem 1.8 (The spectrum in terms of active vertices).**

$$\forall s \in \mathrm{Nat},\; \forall G \in \mathrm{Coloring}\left(s\right),\; \forall v \in Vertex,\; \forall t \in \mathrm{Nat},\; (v \in \mathrm{active}\left(G, t\right)) \Leftrightarrow ((\mathrm{first}\left(G, v\right) \le t) \land (t < \mathrm{stop}\left(G, v\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Coloring15.mem_active` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

An active vertex at t has t in its half-open spectrum, and conversely.

**Theorem 1.9 (Counting active vertices).**

$$\forall s \in \mathrm{Nat},\; \forall G \in \mathrm{Coloring}\left(s\right),\; \forall t \in \mathrm{Nat},\; \mathrm{card}\left(\mathrm{active}\left(G, t\right)\right) = 2 \cdot \mathrm{card}\left(\mathrm{matching}\left(G, t\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Coloring15.active_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Every edge contributes its two distinct endpoints, and properness makes these endpoint sets disjoint within a color.

**Definition 1.10 (Edges internal to a vertex set).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Coloring15.inside`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Coloring15.inside` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Filter the supplied edge set by membership of both endpoints in S.

**Theorem 1.11 (A single triangular contribution).**

$$\forall s \in \mathrm{Nat},\; \forall G \in \mathrm{Coloring}\left(s\right),\; \forall t \in \mathrm{Nat},\; \forall x \in \mathrm{Nat},\; \forall y \in \mathrm{Nat},\; \forall b \in \mathrm{Nat},\; \forall S \in \mathrm{Finset}\left(Vertex\right),\; ((\mathrm{card}\left(S\right) = 2 \cdot b) \land (\mathrm{card}\left(\mathrm{sdiff}\left(S, \mathrm{active}\left(G, t\right)\right)\right) + \mathrm{card}\left(\mathrm{sdiff}\left(\mathrm{active}\left(G, t\right), S\right)\right) \le 2 \cdot \mathrm{max}\left(x - y, y - x\right))) \Rightarrow (\mathrm{weight}\left(x, b, y\right) \le \mathrm{Int}\left(\mathrm{card}\left(\mathrm{inside}\left(S, \mathrm{matching}\left(G, t\right)\right)\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Coloring15.weight_le_internal` (`✓ std3`). ∎

*Citation.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

A non-internal matching edge consumes a distinct active vertex outside S. The bound uses the cardinality of the symmetric difference of S and the active set.

**Theorem 1.12 (Matching contributions and simple-pair capacity).**

$$\forall G \in \mathrm{Coloring}\left(24\right),\; \forall coord \in \mathrm{Fin}\left(24\right) \to \mathrm{Nat},\; \forall x \in \mathrm{Nat},\; \forall b \in \mathrm{Nat},\; \forall S \in \mathrm{Finset}\left(Vertex\right),\; ((\mathrm{card}\left(S\right) = 2 \cdot b) \land (\forall t \in \mathrm{Fin}\left(24\right),\; \mathrm{card}\left(\mathrm{sdiff}\left(S, \mathrm{active}\left(G, \mathrm{val}\left(t\right) + 1\right)\right)\right) + \mathrm{card}\left(\mathrm{sdiff}\left(\mathrm{active}\left(G, \mathrm{val}\left(t\right) + 1\right), S\right)\right) \le 2 \cdot \mathrm{max}\left(x - \mathrm{coord}\left(t\right), \mathrm{coord}\left(t\right) - x\right))) \Rightarrow (\sum_{t:\mathrm{Fin}\left(24\right)} (\mathrm{weight}\left(x, b, \mathrm{coord}\left(t\right)\right)) \le \mathrm{Int}\left(b\right) \cdot (2 \cdot \mathrm{Int}\left(b\right) - 1))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Coloring15.sum_weight_le_cap` (`✓ std3`). ∎

*Citation.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Sum the lower bounds over the 24 colors and use the partition into disjoint color classes. For a cut with 2b active vertices, there are at most b(2b − 1) internal edges.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Coloring15.Coloring`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Coloring15.Pair`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Coloring15.Vertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Coloring15.active`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Coloring15.active_card`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Coloring15.ends`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Coloring15.inside`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Coloring15.matching`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Coloring15.mem_active`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Coloring15.sum_weight_le_cap`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Coloring15.truncate`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Coloring15.weight_le_internal`
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Potential15](Potential15.md)
