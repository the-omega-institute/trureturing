# The logarithmic Randić bound

## Abstract

Cazenave’s Table 1 row 29 holds with nonnegative spread and maximum-degree corrections.

**Definition 1.1 (Vertex score).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/CazenaveRandicLogBound.score`

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/CazenaveRandicLogBound.score` (`✓ std3`).

*Citation.* Tristan Cazenave (2026). *Lemmas and Conjectures in Spectral Graph Theory*. URL: <https://arxiv.org/html/2611.03879v2#S2.T1>.

*Commentary.*

For a simple graph G with N = n + 2 vertices, the score at v is R + log(d_v/(N − d_v)). R is the sum over unordered edges of the reciprocal square root of the product of endpoint degrees. It is the existing randic definition in CazenaveRandicSpectralBound.

**Definition 1.2 (Edge degree product spread).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/CazenaveRandicLogBound.edgeSpread`

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/CazenaveRandicLogBound.edgeSpread` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Tristan Cazenave (2026). *Lemmas and Conjectures in Spectral Graph Theory*. URL: <https://arxiv.org/html/2611.03879v2#S2.T1>.

*Acknowledgement.* O. Favaron, M. Mahéo and J.-F. Saclé (1993). *Some eigenvalue properties in graphs (conjectures of Graffiti II)*. DOI: [10.1016/0012-365X(93)90156-N](https://doi.org/10.1016/0012-365X(93)90156-N). URL: <https://doi.org/10.1016/0012-365X(93)90156-N>.

*Commentary.*

H is the maximum of zero and the squared differences of the square roots of degree products of two actual edges. The total function is zero for edgeless graphs, and H is positive whenever two edges have unequal degree products. The maximum uses ordered vertex pairs with adjacency filtering.

**Theorem 1.3 (Strict second adjacency eigenvalue bound with spread and degree corrections).**

$$\forall n \in Nat,\; \forall G \in \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n+2\right)\right),\; \operatorname{Connected}\left(G\right) \Rightarrow \operatorname{adjEig}\left(G, 1\right)+\frac{\operatorname{edgeSpread}\left(G\right)}{8\operatorname{maxDegree}\left(G\right)^{3}}+\frac{\operatorname{maxDegree}\left(G\right)-1}{2\operatorname{maxDegree}\left(G\right)} < \operatorname{max}\left(\operatorname{image}\left(\operatorname{score}\left(G\right), \operatorname{univ}\left(\operatorname{Fin}\left(n+2\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/CazenaveRandicLogBound.result` (`✓ std3`). ∎

*Resolves.* `Problems/op-cazenave2611-randic-log-bound` (proved) by `D5/S3/Combinatorics/SpectralGraph/CazenaveRandicLogBound.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"op-cazenave2611-randic-log-bound","declaration_gid":"D5/S3/Combinatorics/SpectralGraph/CazenaveRandicLogBound.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Tristan Cazenave (2026). *Lemmas and Conjectures in Spectral Graph Theory*. URL: <https://arxiv.org/html/2611.03879v2#S2.T1>.

*Acknowledgement.* Yinchen Liu, Quanyu Tang and Shengtong Zhang (2026). *The positive and negative square-energy conjecture*. DOI: [10.48550/arXiv.2607.18031](https://doi.org/10.48550/arXiv.2607.18031). URL: <https://arxiv.org/abs/2607.18031v1>.

*Acknowledgement.* O. Favaron, M. Mahéo and J.-F. Saclé (1993). *Some eigenvalue properties in graphs (conjectures of Graffiti II)*. DOI: [10.1016/0012-365X(93)90156-N](https://doi.org/10.1016/0012-365X(93)90156-N). URL: <https://doi.org/10.1016/0012-365X(93)90156-N>.

*Commentary.*

Table 1 row 29, arXiv:2611.03879v2, corpus #708250, states that the second algebraically largest adjacency eigenvalue is at most the maximum vertex score. All eigenvalue occurrences are retained with multiplicity. The proof ranges over every N ≥ 2 using Fin (n + 2), with simple undirected connected graphs. Decidability is classical and the proof applies with every decidable adjacency instance.

Write m for the edge count, ρ for λ₁, t for max(λ₂,0), and Δ for maximum degree. Favaron–Mahéo–Saclé gives m ≤ ρR using the square-root degree vector and the Rayleigh bound. The adjacency trace square is 2m, and the positive and negative spectral parts give ρ² + t² + s⁻ ≤ 2m. Liu–Tang–Zhang Theorem 1.2 gives s⁻ ≥ N − 1. The Lean proof derives this premise by using the original supported doubly nonnegative bound of NormalizedCliqueBlocks on the nonedge fold of the positive spectral part from HuHanSquareEnergy. The fold preserves the positive-part square trace as mass and its edge entries are squares.

For an oriented edge uv write a = sqrt(d_u d_v). The residual a/ρ + ρ/a − 2 is nonnegative and the sum of these residuals over oriented edges is at most 2(ρR − m). Extracting a single edge residual from this sum and using a ≤ Δ gives (a − ρ)² ≤ 2ρΔ(ρR − m). Two edges with roots a and b therefore satisfy (a − b)² ≤ 8ρΔ(ρR − m). Taking the maximum gives H ≤ 8ρΔ(ρR − m).

Completing the square with the residual estimate gives (N − 1)/(2Δ) + H/(8Δ³) ≤ R − λ₂ since 0 < ρ ≤ Δ. Since 1 ≤ Δ < N, the positive ratio x = (N − Δ)/Δ satisfies log x < (N − Δ)/(2Δ). Subtracting this strict upper bound from the quantitative gap leaves H/(8Δ³) + (Δ − 1)/(2Δ). A maximum-degree vertex maximizes the score by monotonicity of the degree ratio and logarithm. Hence λ₂ plus both corrections is strictly below the maximum score. Both corrections are nonnegative, so the theorem implies the strict and weak source bounds. The spread term is positive when edge degree products vary, and the degree term is positive when Δ > 1.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CazenaveRandicLogBound.edgeSpread`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CazenaveRandicLogBound.result`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CazenaveRandicLogBound.score`
- Dependency: [D5/S3/Combinatorics/SignedGraphSpectral/HuHanSquareEnergy](../SignedGraphSpectral/HuHanSquareEnergy.md)
- Dependency: [D5/S3/Combinatorics/SpectralGraph/CazenaveRandicSpectralBound](CazenaveRandicSpectralBound.md)
