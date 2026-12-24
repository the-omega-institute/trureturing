# The Randić–radius inequality

## Abstract

A depth-four 27-ary tree refutes Cazenave's Table 1 row 39.

**Definition 1.1 (The labeled depth-four word tree).**

$$(\operatorname{finTree} : \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(551879+2\right)\right)) = (\operatorname{tree}).\operatorname{comap}\left((\operatorname{labelVertices}).\operatorname{symm}\right)$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/CazenaveRandicRadiusRefutation.finTree` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Tristan Cazenave (2026). *Lemmas and Conjectures in Spectral Graph Theory*. URL: <https://arxiv.org/abs/2611.03879v1>.

*Commentary.*

The local graph tree has words of length at most four over Fin 27 for vertices and an edge from each nonempty word to its parent. The local equivalence labelVertices gives a bijection with Fin (551879 + 2). The displayed comap gives the induced labeling.

**Definition 1.2 (Decidable adjacency).**

$$\operatorname{finTreeDecidableAdj} : \operatorname{DecidableRel}\left((\operatorname{finTree}).\operatorname{Adj}\right)$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/CazenaveRandicRadiusRefutation.finTreeDecidableAdj` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Tristan Cazenave (2026). *Lemmas and Conjectures in Spectral Graph Theory*. URL: <https://arxiv.org/abs/2611.03879v1>.

*Commentary.*

The SimpleGraph comap instance transports the word tree's decidable adjacency to the labeled graph.

**Theorem 1.3 (Tree, radius and adjacency eigenvalue).**

$$(\operatorname{finTree}).\operatorname{IsTree} \land \left((\operatorname{finTree}).\operatorname{radius} = 4 \land \operatorname{CazenaveRandicSpectralBound}.\operatorname{adjEig}\left(\operatorname{finTree}, 0\right) = 9\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/CazenaveRandicRadiusRefutation.finTree_properties` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tristan Cazenave (2026). *Lemmas and Conjectures in Spectral Graph Theory*. URL: <https://arxiv.org/abs/2611.03879v1>.

*Commentary.*

The tree has radius four and largest algebraic adjacency eigenvalue nine.

**Definition 1.4 (Table 1 row 39).**

$$\operatorname{claim} = (\forall n \in \mathrm{Nat},\; \forall G \in \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n+2\right)\right),\; [\operatorname{DecidableRel}\left((G).\operatorname{Adj}\right)] (G).\operatorname{Connected} \Rightarrow \operatorname{CazenaveRandicSpectralBound}.\operatorname{randic}\left(G\right) \le (\operatorname{CazenaveRandicSpectralBound}.\operatorname{adjEig}\left(G, 0\right))^{1+((G).\operatorname{radius}).\operatorname{toNat}})$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/CazenaveRandicRadiusRefutation.claim` (`✓ std3`).

*Citation.* Tristan Cazenave (2026). *Lemmas and Conjectures in Spectral Graph Theory*. URL: <https://arxiv.org/html/2611.03879v2#S2.T1>.

*Commentary.*

Table 1 of arXiv:2611.03879v2 gives “R ≤ λ₁^(1 + rad)” in row 39, which corresponds to companion identifier 1009909 in the preregistration. Section 1 assumes a finite simple undirected connected graph with at least two vertices. Fin (n + 2) supplies the labels and the order bound. The instance binder supplies decidable adjacency. Index 0 is the largest algebraic adjacency eigenvalue. The radius of a connected finite graph is finite, so toNat gives its ordinary natural-number radius. The left side is the Randić sum over unordered edges.

**Theorem 1.5 (Refutation by the labeled word tree).**

$$\neg (\forall n \in \mathrm{Nat},\; \forall G \in \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n+2\right)\right),\; [\operatorname{DecidableRel}\left((G).\operatorname{Adj}\right)] (G).\operatorname{Connected} \Rightarrow \operatorname{CazenaveRandicSpectralBound}.\operatorname{randic}\left(G\right) \le (\operatorname{CazenaveRandicSpectralBound}.\operatorname{adjEig}\left(G, 0\right))^{1+((G).\operatorname{radius}).\operatorname{toNat}})$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/CazenaveRandicRadiusRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/op-cazenave2611-randic-radius` (refuted) by `D5/S3/Combinatorics/SpectralGraph/CazenaveRandicRadiusRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"op-cazenave2611-randic-radius","declaration_gid":"D5/S3/Combinatorics/SpectralGraph/CazenaveRandicRadiusRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Tristan Cazenave (2026). *Lemmas and Conjectures in Spectral Graph Theory*. URL: <https://arxiv.org/abs/2611.03879v1>.

*Commentary.*

The vertex set consists of words of length at most four over Fin 27, with each nonempty word joined to its parent. Relabel the 551881 vertices by Fin (551879 + 2). The root reaches every vertex in at most four steps. For the root, choose any depth-four leaf. For a nonroot vertex, choose a depth-four leaf in a different first-letter branch. Signed depth changes by at most one along an edge and gives distance at least four to the chosen leaf. The positive depth weights (729, 243, 54, 9, 1) satisfy the adjacency eigenvector equation with eigenvalue 9. Comparing any eigenvector at a coordinate maximizing its absolute ratio to these weights bounds the absolute value of its eigenvalue by 9.

Each of the 531441 unordered leaf edges has endpoint degrees 1 and 28. Those edges contribute 531441 / √28. Since √28 < 6 and 6 · 9⁵ < 531441, that contribution exceeds the proposed bound 9⁵.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CazenaveRandicRadiusRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CazenaveRandicRadiusRefutation.finTree`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CazenaveRandicRadiusRefutation.finTreeDecidableAdj`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CazenaveRandicRadiusRefutation.finTree_properties`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CazenaveRandicRadiusRefutation.result`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/CazenaveRandicSpectralBound](CazenaveRandicSpectralBound.md)
