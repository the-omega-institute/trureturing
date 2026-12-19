# A graph with multiset antidimension one

## Abstract

A connected ten-vertex graph has a singleton distance-multiset class outside every nonempty proper set.

**Definition 1.1 (The proposed lower bound of two).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/EstradaMorenoMultisetAntidimensionRefutation.claim`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/EstradaMorenoMultisetAntidimensionRefutation.claim` (`✓ std3`).

*Citation.* Alejandro Estrada-Moreno, Elena Fernández, Dorota Kuziak, Manuel Muñoz-Márquez, Rolando Trujillo-Rasua, and Ismael G. Yero (2025). *On the (k,ℓ)-multiset anonymity measure for social graphs*. DOI: [10.48550/arXiv.2507.08433](https://doi.org/10.48550/arXiv.2507.08433). URL: <https://arxiv.org/html/2507.08433v1>.

*Commentary.*

The second question in §6 of arXiv:2507.08433v1 asks whether the maximum attainable minimum class size κ(G) is at least two for every connected graph G. Section 3.1 supplies the order restriction of at least three vertices. Fin n labels the vertices of each finite simple graph. A nonempty proper set S qualifies when every vertex outside S belongs to a class of size at least two. Two outside vertices share a class when their multisets of shortest-path distances to S agree.

**Theorem 1.2 (A ten-vertex counterexample).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/EstradaMorenoMultisetAntidimensionRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/estrada-moreno-2025-multiset-antidimension-refutation` (refuted) by `D5/S3/Combinatorics/Graph/Distances/EstradaMorenoMultisetAntidimensionRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"estrada-moreno-2025-multiset-antidimension-refutation","declaration_gid":"D5/S3/Combinatorics/Graph/Distances/EstradaMorenoMultisetAntidimensionRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Alejandro Estrada-Moreno, Elena Fernández, Dorota Kuziak, Manuel Muñoz-Márquez, Rolando Trujillo-Rasua, and Ismael G. Yero (2025). *On the (k,ℓ)-multiset anonymity measure for social graphs*. DOI: [10.48550/arXiv.2507.08433](https://doi.org/10.48550/arXiv.2507.08433). URL: <https://arxiv.org/html/2507.08433v1>.

*Commentary.*

Join vertex 0 to vertices 1 through 5. Add the path 1–2–3–4–5 and the edges 3–6, 4–7, 5–8, and 8–9. Each off-diagonal distance entry has a neighboring entry one smaller toward its target. Following these decreases reaches the target and proves connectedness. The edge bound gives the opposite inequality along any walk, so the entries are the graph's actual shortest-path distances.

The finite check covers all 1,022 nonempty proper sets. For each one, some outside vertex differs from every other outside vertex in at least one distance multiplicity. Its class has size one, so no set attains a minimum class size of two.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/EstradaMorenoMultisetAntidimensionRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/EstradaMorenoMultisetAntidimensionRefutation.result`
