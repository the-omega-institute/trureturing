# The Laplacian rank–radius inequality

## Abstract

A depth-four 27-ary tree refutes Cazenave's Table 1 row 38.

**Definition 1.1 (Ordinary Laplacian rank).**

$$\forall V \in \mathrm{Type},\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{DecidableRel}\left((G).\operatorname{Adj}\right)] \operatorname{lapRank}\left(G\right) = ((G).\operatorname{lapMatrix}\left(\mathrm{Real}\right)).\operatorname{rank}$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/CazenaveLaplacianRankRadiusRefutation.lapRank` (`✓ std3`).

*Citation.* Tristan Cazenave (2026). *Lemmas and Conjectures in Spectral Graph Theory*. URL: <https://arxiv.org/abs/2611.03879v1>.

*Commentary.*

The real matrix is the ordinary Laplacian D − A.

**Definition 1.2 (Table 1 row 38).**

$$\operatorname{claim} = (\forall n \in \mathrm{Nat},\; \forall G \in \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n+2\right)\right),\; [\operatorname{DecidableRel}\left((G).\operatorname{Adj}\right)] (G).\operatorname{Connected} \Rightarrow (\operatorname{lapRank}\left(G\right) : \mathrm{Real}) \le (\operatorname{CazenaveRandicSpectralBound}.\operatorname{adjEig}\left(G, 0\right))^{2+((G).\operatorname{radius}).\operatorname{toNat}})$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/CazenaveLaplacianRankRadiusRefutation.claim` (`✓ std3`).

*Citation.* Tristan Cazenave (2026). *Lemmas and Conjectures in Spectral Graph Theory*. URL: <https://arxiv.org/html/2611.03879v2#S2.T1>.

*Commentary.*

Table 1 of arXiv:2611.03879v2 gives “rk(ℒ) ≤ λ₁^(2 + rad)” in row 38, which corresponds to companion identifier 2547129 in the preregistration. Section 1 assumes a finite simple undirected connected graph with at least two vertices. Fin (n + 2) supplies the labels and the order bound. The instance binder supplies decidable adjacency. Index 0 is the largest algebraic adjacency eigenvalue. The radius of a connected finite graph is finite, so toNat gives its ordinary natural-number radius. The left side is ordinary Laplacian rank.

**Theorem 1.3 (Refutation by the labeled word tree).**

$$\neg (\forall n \in \mathrm{Nat},\; \forall G \in \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n+2\right)\right),\; [\operatorname{DecidableRel}\left((G).\operatorname{Adj}\right)] (G).\operatorname{Connected} \Rightarrow (\operatorname{lapRank}\left(G\right) : \mathrm{Real}) \le (\operatorname{CazenaveRandicSpectralBound}.\operatorname{adjEig}\left(G, 0\right))^{2+((G).\operatorname{radius}).\operatorname{toNat}})$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/CazenaveLaplacianRankRadiusRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/op-cazenave2611-rank-radius` (refuted) by `D5/S3/Combinatorics/SpectralGraph/CazenaveLaplacianRankRadiusRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"op-cazenave2611-rank-radius","declaration_gid":"D5/S3/Combinatorics/SpectralGraph/CazenaveLaplacianRankRadiusRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Tristan Cazenave (2026). *Lemmas and Conjectures in Spectral Graph Theory*. URL: <https://arxiv.org/abs/2611.03879v1>.

*Commentary.*

The vertex set consists of words of length at most four over Fin 27, with each nonempty word joined to its parent. Relabel the 551881 vertices by Fin (551879 + 2). The root reaches every vertex in at most four steps. For the root, choose any depth-four leaf. For a nonroot vertex, choose a depth-four leaf in a different first-letter branch. Signed depth changes by at most one along an edge and gives distance at least four to the chosen leaf. The positive depth weights (729, 243, 54, 9, 1) satisfy the adjacency eigenvector equation with eigenvalue 9. Comparing any eigenvector at a coordinate maximizing its absolute ratio to these weights bounds the absolute value of its eigenvalue by 9.

The real rank of the ordinary Laplacian is 551880. Connectedness makes its kernel one-dimensional, and rank–nullity gives the rank. The proposed upper bound is 9⁶ = 531441.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CazenaveLaplacianRankRadiusRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CazenaveLaplacianRankRadiusRefutation.lapRank`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CazenaveLaplacianRankRadiusRefutation.result`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/CazenaveRandicRadiusRefutation](CazenaveRandicRadiusRefutation.md)
