# The two-vertex deficit at first gap three

## Abstract

Let G be a finite simple graph and let a1 and a2 be natural numbers with a1 ≥ 4. If every inclusion-maximal independent set has at least a1 vertices, every inclusion-maximal vertex set inducing a bipartite subgraph has order a2 = a1 + 3 (first gap three), and G has order a2 + 2 (a two-vertex deficit), then G has a vertex of degree at most one.

**Theorem 1.1 (A vertex of degree at most one).**

$$\forall (V: Type) [\operatorname{Fintype}\left(V\right)], \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \forall a1 \in Nat,\; \forall a2 \in Nat,\; 4 \le a1 \Rightarrow \left(a2 = a1 + 3 \Rightarrow \left(\operatorname{card}\left(V\right) = a2 + 2 \Rightarrow \left(\left(\forall I \in \operatorname{Finset}\left(V\right),\; \operatorname{Maximal}\left((\lambda T: \operatorname{Finset}\left(V\right) \mapsto \operatorname{IsIndepSet}\left(G, T\right)), I\right) \Rightarrow a1 \le \operatorname{card}\left(I\right)\right) \Rightarrow \left(\left(\forall S \in \operatorname{Finset}\left(V\right),\; \operatorname{Maximal}\left((\lambda T: \operatorname{Finset}\left(V\right) \mapsto \operatorname{Colorable}\left(\operatorname{induce}\left(G, (T: \operatorname{Set}\left(V\right))\right), 2\right)), S\right) \Rightarrow \operatorname{card}\left(S\right) = a2\right) \Rightarrow \left(\exists v \in V,\; \operatorname{degree}\left(G, v\right) \le 1\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Products/BoyerGapThreeDeficitTwo.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Geoffrey Boyer, Kirsti Kuenzel, Jeremy Lyle, Ryan Pellico (2025). *Well-hued graphs with first difference two*. DOI: [10.48550/arXiv.2506.04993](https://doi.org/10.48550/arXiv.2506.04993). URL: <https://arxiv.org/abs/2506.04993v1>.

*Commentary.*

In the classification question at the end of Section 5 of arXiv:2506.04993v1, take the order of the graph to be two more than the common maximal induced bipartite order. The obstruction applies to any finite simple graph, including disconnected graphs. Maximality is by inclusion, and bipartiteness is expressed by two-colorability of the induced graph.

Assume every vertex has degree at least two. Finiteness allows any bipartite set to be extended to a maximal one. The common maximal bipartite order a2 and the total order a2 + 2 leave exactly two omitted vertices for every such set. Each color class of the nonisolated vertices, together with the isolates, is maximal independent. An omitted vertex with no neighbor in that side could be inserted after recoloring the isolates. Adding the two independent-set size lower bounds counts each isolate twice, giving at least 2a1 − a2 = a1 − 3 isolates by the first-gap equation. The bound a1 ≥ 4 guarantees at least one isolate in every such set. Each isolate has open neighborhood equal to the omitted pair.

A three-coloring supplies three disjoint omitted pairs by extending each union of two color classes. The three sets of isolates are disjoint by their exact neighborhoods, and they avoid all three pairs. If an isolate of one retained set belonged to a second omitted pair, an isolate for that second pair could be inserted into the first set by recoloring the first isolate to match the other neighbor. The six omitted vertices and at least three times the difference between a1 and three isolates fit into a1 plus five vertices, so a1 is four and the graph has nine vertices. Each pair contributes at least one isolate. Together the isolates form an independent triple and dominate all six omitted vertices, contrary to the lower bound of four on maximal independent sets.

Every omitted pair must therefore be an edge, since an independent pair would allow a third color. Extend one such edge to a maximal bipartite set. A vertex whose neighborhood is that edge makes a triangle with it and must be omitted. Both of its neighbors were retained, so the new omitted pair is independent, a contradiction.

The bound a1 ≥ 4 is sharp. Join one vertex of a K4 to two opposite vertices of a C4. The resulting graph has minimum degree two. Every maximal independent set contains one clique vertex and two cycle vertices. The attached clique vertex leaves an independent pair available on the cycle, and the other clique vertices leave the whole cycle available. For k ≥ 2, any selection of at most k clique vertices extends to a k-colorable set containing the whole cycle. The two attached cycle vertices share a color that can differ from the attached clique vertex's color. Thus a maximal set contains the whole cycle and min(k, 4) clique vertices. The maximal induced k-colorable orders for k = 1 through 4 are (3, 6, 7, 8), giving a2 = a1 + 3 and n = a2 + 2 at a1 = 3. The mathematical argument and exact finite enumeration of all 256 vertex subsets verify this example, which remains uncompiled in Lean. [Issue comment](https://github.com/the-omega-institute/trureturing/issues/41450#issuecomment-7499852401)

The hypotheses give at least nine vertices. In the connected case this makes every degree positive, so the vertex furnished by the theorem has degree one. The classification for general first-gap-three graphs remains open.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Products/BoyerGapThreeDeficitTwo.result`
