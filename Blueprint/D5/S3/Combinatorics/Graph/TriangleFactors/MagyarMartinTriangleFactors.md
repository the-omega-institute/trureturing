# Magyar–Martin Conjecture 5.1

## Abstract

Triangle factors in consecutive blow-ups need not descend to the original graph.

**Definition 1.1 (Triangle factor).**

Lean statement: `D5/S3/Combinatorics/Graph/TriangleFactors/MagyarMartinTriangleFactors.HasTriangleFactor`

*Formalization.* `D5/S3/Combinatorics/Graph/TriangleFactors/MagyarMartinTriangleFactors.HasTriangleFactor` (`✓ std3`).

*Citation.* Csaba Magyar and Ryan R. Martin (2002). *Tripartite Version of the Corrádi–Hajnal Theorem*. DOI: [10.48550/arXiv.1605.06647](https://doi.org/10.48550/arXiv.1605.06647). URL: <https://arxiv.org/abs/1605.06647v1>.

*Commentary.*

A finite family of three-vertex cliques covers each vertex in exactly one member.

**Definition 1.2 (Uniform blow-up).**

Lean statement: `D5/S3/Combinatorics/Graph/TriangleFactors/MagyarMartinTriangleFactors.blowUp`

*Formalization.* `D5/S3/Combinatorics/Graph/TriangleFactors/MagyarMartinTriangleFactors.blowUp` (`✓ std3`).

*Citation.* Csaba Magyar and Ryan R. Martin (2002). *Tripartite Version of the Corrádi–Hajnal Theorem*. DOI: [10.48550/arXiv.1605.06647](https://doi.org/10.48550/arXiv.1605.06647). URL: <https://arxiv.org/abs/1605.06647v1>.

*Commentary.*

Vertices are pairs of an original vertex and a clone index in Fin t. Pulling adjacency back along the first projection gives all edges between clones of adjacent vertices and keeps the clones of any one vertex independent.

**Definition 1.3 (Consecutive blow-up descent).**

$$claim \Leftrightarrow \left(\forall n \in \mathbb{N},\; \forall G \in \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n\right)\right),\; \forall t \in \mathbb{N},\; 0 < t \Rightarrow \left(\left(\operatorname{TF}\left(\operatorname{blowUp}\left(G, t\right)\right) \land \operatorname{TF}\left(\operatorname{blowUp}\left(G, t+1\right)\right)\right) \Rightarrow \operatorname{TF}\left(G\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/TriangleFactors/MagyarMartinTriangleFactors.claim` (`✓ std3`).

*Citation.* Csaba Magyar and Ryan R. Martin (2002). *Tripartite Version of the Corrádi–Hajnal Theorem*. DOI: [10.48550/arXiv.1605.06647](https://doi.org/10.48550/arXiv.1605.06647). URL: <https://arxiv.org/abs/1605.06647v1>.

*Commentary.*

Conjecture 5.1 on printed page 21 asks whether every finite graph with triangle factors in the t- and (t + 1)-clone blow-ups also has a triangle factor. Fin n labels an arbitrary finite vertex set. The conjecture requires t to be positive.

**Definition 1.4 (Balanced tripartite counterexample).**

Lean statement: `D5/S3/Combinatorics/Graph/TriangleFactors/MagyarMartinTriangleFactors.balancedCounterexample`

*Formalization.* `D5/S3/Combinatorics/Graph/TriangleFactors/MagyarMartinTriangleFactors.balancedCounterexample` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Csaba Magyar and Ryan R. Martin (2002). *Tripartite Version of the Corrádi–Hajnal Theorem*. DOI: [10.48550/arXiv.1605.06647](https://doi.org/10.48550/arXiv.1605.06647). URL: <https://arxiv.org/abs/1605.06647v1>.

*Commentary.*

Use three hubs indexed by k in Fin 3. For each block size m in {2, 3}, take m left rows and m right rows, each with one vertex at each position k. Each row is a triangle. The spoke at (m, i, k) joins hub k, position k in left row i, and position k in right row i + k modulo m. These triples supply all edges of the graph. The hub, left and right vertices at position k have colors k, k + 1 and k + 2 modulo 3. Each color fiber has 11 vertices and is independent. The minimum number of neighbors in another part is two.

In the t-clone blow-up for t = 2 or 3, take the spokes of block t, using clone i at the hub and clone zero at both peripheral vertices. The index shift permutes the right rows at each position. Cover each remaining clone of the peripheral vertices by a row triangle at its clone index. These are partitions into 22 and 33 triangles, respectively.

In the base graph, a triangle through hub zero picks a spoke in some left row i. That row triangle is excluded, so position one in row i forces its spoke. This excludes right row i + 1 and forces the spoke at position zero of that right row. That distinct spoke would cover hub zero again.

**Theorem 1.5 (Refutation at two clones).**

$$\neg \left(\forall n \in \mathbb{N},\; \forall G \in \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n\right)\right),\; \forall t \in \mathbb{N},\; 0 < t \Rightarrow \left(\left(\operatorname{TF}\left(\operatorname{blowUp}\left(G, t\right)\right) \land \operatorname{TF}\left(\operatorname{blowUp}\left(G, t+1\right)\right)\right) \Rightarrow \operatorname{TF}\left(G\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TriangleFactors/MagyarMartinTriangleFactors.result` (`✓ std3`). ∎

*Resolves.* `Problems/magyar-martin-consecutive-blow-up-triangle-factors` (refuted) by `D5/S3/Combinatorics/Graph/TriangleFactors/MagyarMartinTriangleFactors.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"magyar-martin-consecutive-blow-up-triangle-factors","declaration_gid":"D5/S3/Combinatorics/Graph/TriangleFactors/MagyarMartinTriangleFactors.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Csaba Magyar and Ryan R. Martin (2002). *Tripartite Version of the Corrádi–Hajnal Theorem*. DOI: [10.48550/arXiv.1605.06647](https://doi.org/10.48550/arXiv.1605.06647). URL: <https://arxiv.org/abs/1605.06647v1>.

*Commentary.*

Substitute the 33-vertex graph and t = 2. Both blow-up factors exist, whereas the base factor would cover hub zero twice. The same graph refutes the descent claim restricted to balanced tripartite graphs. Its minimum of two neighbors in another part lies below the eight required by the degree condition of Theorem 1.2 for parts of size 11.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/TriangleFactors/MagyarMartinTriangleFactors.HasTriangleFactor`
- Truth anchor: `D5/S3/Combinatorics/Graph/TriangleFactors/MagyarMartinTriangleFactors.balancedCounterexample`
- Truth anchor: `D5/S3/Combinatorics/Graph/TriangleFactors/MagyarMartinTriangleFactors.blowUp`
- Truth anchor: `D5/S3/Combinatorics/Graph/TriangleFactors/MagyarMartinTriangleFactors.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/TriangleFactors/MagyarMartinTriangleFactors.result`
