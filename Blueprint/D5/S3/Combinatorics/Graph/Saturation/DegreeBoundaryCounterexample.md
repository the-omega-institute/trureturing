# Łuczak–Polcyn–Reiher Question 5.4

## Abstract

A nine-vertex maximal triangle-free graph refutes Question 5.4 at the minimum degree boundary.

**Definition 1.1 (Enlarged blow-up assertion).**

$$\forall n \in \mathbb{N},\; \forall G \in \mathrm{SimpleGraph}\left(\mathrm{Fin}\left(n\right)\right),\; [\mathrm{DecidableRel}\left(\mathrm{Adj}\left(G\right)\right)], \mathrm{MaximalTriangleFree}\left(G\right) \Rightarrow \left(n \le 3 \times \mathrm{minDegree}\left(G\right) \Rightarrow \left(\left(\exists v \in \mathrm{Fin}\left(n\right),\; n < 3 \times \mathrm{degree}\left(G, v\right)\right) \Rightarrow \mathrm{FamilyOrderBlowUp}\left(G\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Saturation/DegreeBoundaryCounterexample.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Tomasz Łuczak, Joanna Polcyn, and Christian Reiher (2024). *Strong Brandt–Thomassé Theorems*. DOI: [10.48550/arXiv.2406.10745](https://doi.org/10.48550/arXiv.2406.10745). URL: <https://arxiv.org/abs/2406.10745v1>.

*Commentary.*

Question 5.4 asks whether every maximal triangle-free graph with minimum degree at least n/3 and some degree strictly greater than n/3 is a blow-up of an Andrásfai or Vega graph. The formal claim allows every simple base graph of either family order. A blow-up is represented by a surjective map preserving and reflecting adjacency. The Andrásfai orders are 3i−1 for i at least one. A Vega graph adds six hexagon vertices and two outer vertices to an Andrásfai graph with i at least two, then deletes up to two specified vertices. Its order is 3i−1+8−μ−ν with μ and ν in {0,1}. For a base with n vertices, choose a bijection to Fin n, transport adjacency along its inverse, and compose the original quotient with the bijection. Surjectivity and the adjacency equivalence are preserved.

**Theorem 1.2 (Refutation).**

$$\neg (\forall n \in \mathbb{N},\; \forall G \in \mathrm{SimpleGraph}\left(\mathrm{Fin}\left(n\right)\right),\; [\mathrm{DecidableRel}\left(\mathrm{Adj}\left(G\right)\right)], \mathrm{MaximalTriangleFree}\left(G\right) \Rightarrow \left(n \le 3 \times \mathrm{minDegree}\left(G\right) \Rightarrow \left(\left(\exists v \in \mathrm{Fin}\left(n\right),\; n < 3 \times \mathrm{degree}\left(G, v\right)\right) \Rightarrow \mathrm{FamilyOrderBlowUp}\left(G\right)\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Saturation/DegreeBoundaryCounterexample.result` (`✓ std3`). ∎

*Resolves.* `Problems/luczak-polcyn-reiher-question-5-4` (refuted) by `D5/S3/Combinatorics/Graph/Saturation/DegreeBoundaryCounterexample.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"luczak-polcyn-reiher-question-5-4","declaration_gid":"D5/S3/Combinatorics/Graph/Saturation/DegreeBoundaryCounterexample.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Tomasz Łuczak, Joanna Polcyn, and Christian Reiher (2024). *Strong Brandt–Thomassé Theorems*. DOI: [10.48550/arXiv.2406.10745](https://doi.org/10.48550/arXiv.2406.10745). URL: <https://arxiv.org/abs/2406.10745v1>.

*Commentary.*

Brendan McKay’s Ramsey (3,5,9) catalogue, r35_9.g6, line 78 (graph6 H?qahro), contains this graph. The isomorphism sends vertices 0 through 8 to catalogue vertices (4,0,5,6,3,7,1,8,2). It also occurs as the induced subgraph obtained by deleting 7, 9 and 11 from the k=2 Cayley graph on Z/12Z with differences ±2 and ±3 in §5.1 of the source. The graph has the six-cycle on vertices 0 through 5, the path 6–7–8 and attachments 6–0, 6–3, 7–1, 7–4, 8–2, 8–5. Every distinct nonadjacent pair has a common neighbor and there are no triangles. Thus it is maximal triangle-free under edge inclusion. Its minimum degree is three and vertex 7 has degree four.

All nine open neighborhoods differ. Equal images under a blow-up quotient would force equal neighborhoods, so the surjective quotient would be bijective. The base would have order nine. Nine is neither an Andrásfai order nor a Vega order, the latter being at least eleven. The graph therefore excludes even the enlarged class.

The contribution is the use of this catalogued graph as a formally verified counterexample to Question 5.4. Literature priority for that use remains unverified.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Saturation/DegreeBoundaryCounterexample.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/Saturation/DegreeBoundaryCounterexample.result`
