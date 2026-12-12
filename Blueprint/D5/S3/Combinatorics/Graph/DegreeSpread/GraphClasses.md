# Degeneracy and construction orders

## Abstract

Construction orders for maximal degeneracy and d-trees.

**Definition 1.1 (Induced-subgraph degeneracy).**

$$\operatorname{IsDegenerate}\left(G, d\right) \Leftrightarrow \left(\forall S \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; S \ne \emptyset \Rightarrow \left(\exists v \in S,\; \operatorname{deg}\left(\operatorname{induce}\left(G, S\right), v\right) \le d\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/DegreeSpread/GraphClasses.IsDegenerate` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yair Caro and Christina Zarb (2026). *Spreads of degrees in maximal d-degenerate graphs*. DOI: [10.48550/arXiv.2612.16300](https://doi.org/10.48550/arXiv.2612.16300). URL: <https://arxiv.org/abs/2612.16300v1>.

*Commentary.*

CaroZarb.IsDegenerate measures the degree inside each nonempty induced subgraph of G on Fin n. Deleting edges can only lower degrees, so induced subgraphs suffice for the paper's degeneracy condition.

**Definition 1.2 (Edge-maximal degeneracy).**

$$\operatorname{IsMaximalDegenerate}\left(G, d\right) \Leftrightarrow \left(\operatorname{IsDegenerate}\left(G, d\right) \land \left(\forall H \in \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n\right)\right),\; G < H \Rightarrow \left(\neg \operatorname{IsDegenerate}\left(H, d\right)\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/DegreeSpread/GraphClasses.IsMaximalDegenerate` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yair Caro and Christina Zarb (2026). *Spreads of degrees in maximal d-degenerate graphs*. DOI: [10.48550/arXiv.2612.16300](https://doi.org/10.48550/arXiv.2612.16300). URL: <https://arxiv.org/abs/2612.16300v1>.

*Commentary.*

The strict graph order means edge inclusion on the same vertex set.

**Lemma 1.3 (Earlier neighbors).**

$$v \in \operatorname{backNeighbors}\left(G, o, i\right) \Leftrightarrow \left(\operatorname{Adj}\left(G, \operatorname{o}\left(i\right), v\right) \land \operatorname{position}\left(o, v\right) < i\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DegreeSpread/GraphClasses.mem_backNeighbors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yair Caro and Christina Zarb (2026). *Spreads of degrees in maximal d-degenerate graphs*. DOI: [10.48550/arXiv.2612.16300](https://doi.org/10.48550/arXiv.2612.16300). URL: <https://arxiv.org/abs/2612.16300v1>.

*Commentary.*

The order o maps positions to vertices. Its inverse gives each vertex's position.

**Definition 1.4 (Saturated construction order).**

$$\operatorname{IsSaturatedOrder}\left(G, d, o\right) \Leftrightarrow \left(\forall i \in \operatorname{Fin}\left(n\right),\; \left|\operatorname{backNeighbors}\left(G, o, i\right)\right| = \operatorname{min}\left(d, i\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/DegreeSpread/GraphClasses.IsSaturatedOrder` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yair Caro and Christina Zarb (2026). *Spreads of degrees in maximal d-degenerate graphs*. DOI: [10.48550/arXiv.2612.16300](https://doi.org/10.48550/arXiv.2612.16300). URL: <https://arxiv.org/abs/2612.16300v1>.

*Commentary.*

Positions are indexed from zero, so there are exactly i earlier vertices at position i.

**Theorem 1.5 (Maximality is equivalent to saturation).**

$$\operatorname{IsMaximalDegenerate}\left(G, d\right) \Leftrightarrow \left(\exists o \in \operatorname{Perm}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{IsSaturatedOrder}\left(G, d, o\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DegreeSpread/GraphClasses.isMaximalDegenerate_iff_exists_saturatedOrder` (`✓ std3`). ∎

*Citation.* Yair Caro and Christina Zarb (2026). *Spreads of degrees in maximal d-degenerate graphs*. DOI: [10.48550/arXiv.2612.16300](https://doi.org/10.48550/arXiv.2612.16300). URL: <https://arxiv.org/abs/2612.16300v1>.

*Commentary.*

Backward elimination gives an order with at most d earlier neighbors at every step. A deficient row allows a missing edge to be added while preserving that bound. Saturation conversely attains the edge bound by counting each edge at its later endpoint.

**Lemma 1.6 (Earlier neighbors in the initial clique).**

$$\left(\operatorname{IsSaturatedOrder}\left(G, d, o\right) \land i \le d\right) \Rightarrow \operatorname{backNeighbors}\left(G, o, i\right) = \operatorname{earlierVertices}\left(o, i\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DegreeSpread/GraphClasses.backNeighbors_eq_earlierVertices` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yair Caro and Christina Zarb (2026). *Spreads of degrees in maximal d-degenerate graphs*. DOI: [10.48550/arXiv.2612.16300](https://doi.org/10.48550/arXiv.2612.16300). URL: <https://arxiv.org/abs/2612.16300v1>.

*Commentary.*

When the index is at most d, saturation fills every available earlier position. This includes position d when it exists.

**Definition 1.7 (The d-tree condition).**

$$\operatorname{IsDTree}\left(G, d\right) \Leftrightarrow \left(d \le n \land \left(\exists o \in \operatorname{Perm}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{IsSaturatedOrder}\left(G, d, o\right) \land \left(\forall i \in \operatorname{Fin}\left(n\right),\; d \le i \Rightarrow \operatorname{IsClique}\left(G, \operatorname{backNeighbors}\left(G, o, i\right)\right)\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/DegreeSpread/GraphClasses.IsDTree` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yair Caro and Christina Zarb (2026). *Spreads of degrees in maximal d-degenerate graphs*. DOI: [10.48550/arXiv.2612.16300](https://doi.org/10.48550/arXiv.2612.16300). URL: <https://arxiv.org/abs/2612.16300v1>.

*Commentary.*

Saturation gives the initial complete graph on d vertices and makes the graph edge-maximal d-degenerate. Every later vertex has exactly d earlier neighbors, and the clique condition applies to those neighbors.

**Lemma 1.8 (Every degree is at least d).**

$$\left(\operatorname{IsSaturatedOrder}\left(G, d, o\right) \land d < n\right) \Rightarrow \left(\forall v \in \operatorname{Fin}\left(n\right),\; d \le \operatorname{deg}\left(G, v\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DegreeSpread/GraphClasses.degree_ge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yair Caro and Christina Zarb (2026). *Spreads of degrees in maximal d-degenerate graphs*. DOI: [10.48550/arXiv.2612.16300](https://doi.org/10.48550/arXiv.2612.16300). URL: <https://arxiv.org/abs/2612.16300v1>.

*Commentary.*

The first d + 1 positions form a clique. Every subsequent vertex has d earlier neighbors.

**Lemma 1.9 (The last vertex has degree d).**

$$\left(\operatorname{IsSaturatedOrder}\left(G, d, o\right) \land d < n\right) \Rightarrow \operatorname{deg}\left(G, \operatorname{o}\left(n - 1\right)\right) = d$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DegreeSpread/GraphClasses.degree_last` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yair Caro and Christina Zarb (2026). *Spreads of degrees in maximal d-degenerate graphs*. DOI: [10.48550/arXiv.2612.16300](https://doi.org/10.48550/arXiv.2612.16300). URL: <https://arxiv.org/abs/2612.16300v1>.

*Commentary.*

Every neighbor of the final vertex precedes it, and its saturated row has size d.

**Theorem 1.10 (Total degree excess).**

$$\operatorname{IsMaximalDegenerate}\left(G, d\right) \Rightarrow \sum_{v\in\operatorname{Fin}\left(n\right)} (\operatorname{deg}\left(G, v\right) - d) = d \cdot (n - d - 1)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DegreeSpread/GraphClasses.sum_degree_excess` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yair Caro and Christina Zarb (2026). *Spreads of degrees in maximal d-degenerate graphs*. DOI: [10.48550/arXiv.2612.16300](https://doi.org/10.48550/arXiv.2612.16300). URL: <https://arxiv.org/abs/2612.16300v1>.

*Commentary.*

The sum is over all vertices and subtraction is in the natural numbers. For d < n, the degree lower bound makes each subtraction exact and the handshake identity converts the saturated edge count to total excess. For n ≤ d, each degree is below n, so every summand and the right-hand side are zero.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeSpread/GraphClasses.IsDTree`
- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeSpread/GraphClasses.IsDegenerate`
- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeSpread/GraphClasses.IsMaximalDegenerate`
- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeSpread/GraphClasses.IsSaturatedOrder`
- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeSpread/GraphClasses.backNeighbors_eq_earlierVertices`
- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeSpread/GraphClasses.degree_ge`
- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeSpread/GraphClasses.degree_last`
- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeSpread/GraphClasses.isMaximalDegenerate_iff_exists_saturatedOrder`
- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeSpread/GraphClasses.mem_backNeighbors`
- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeSpread/GraphClasses.sum_degree_excess`
- Dependency: [D5/S3/Combinatorics/Graph/DeletionResilientCliques/ColorableInducedSubgraph](../DeletionResilientCliques/ColorableInducedSubgraph.md)
