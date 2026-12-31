# Holographic extreme rays beyond finite trees

## Abstract

Ray 207 has no forest realization and both tree conjectures fail at every party count from six onward.

N counts physical parties. The purifier supplies one additional color. Vertices of any one color may occur repeatedly. Capacities are nonnegative real numbers. A tree topology may include zero edges, so acyclic positive support suffices.

**Definition 1.1 (Forest realizability of ray 207 or a surviving tree conjecture).**

$$claim \Leftrightarrow (\operatorname{HasFiniteForestRealization}\left(6, primitive\right) \lor (\exists N: \mathbb{N}, 6 \le N \land (\operatorname{TreeTopologyConjecture}\left(N\right) \lor \operatorname{TreeMinCutSubspaceConjecture}\left(N\right))))$$

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeTopologyRefutation.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sergio Hernández-Cuenca, Veronika E. Hubeny and Massimiliano Rota (2022). *The holographic entropy cone from marginal independence*. DOI: [10.1007/JHEP09(2022)190](https://doi.org/10.1007/JHEP09(2022)190). URL: <https://arxiv.org/abs/2204.00075v1>.

*Commentary.*

The disjunction combines the open forest case with the two assertions of Section 6.2 at a single party count of at least six. C3 quantifies over every nowhere-zero holographic extreme ray. C4 requires equality of the real spans of two entropy cells. Each cell keeps the support and all minimizing sides for every coalition fixed.

**Theorem 1.2 (Refutation for both parities and the second published ray).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeTopologyRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/hernandez-cuenca-hubeny-rota-2022-all-n-c3-c4-and-er207-refutation` (refuted) by `D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeTopologyRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"hernandez-cuenca-hubeny-rota-2022-all-n-c3-c4-and-er207-refutation","declaration_gid":"D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeTopologyRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Temple He, Veronika E. Hubeny and Massimiliano Rota (2025). *Algorithmic construction of SSA-compatible extreme rays of the subadditivity cone and the N=6 solution*. DOI: [10.1007/JHEP06(2025)055](https://doi.org/10.1007/JHEP06(2025)055). URL: <https://arxiv.org/abs/2412.15364v3>.

*Commentary.*

The published graph has twice the primitive coordinates of ray 207. Tight cut identities constrain canonical cut signatures. The checked coverage bounds would extend a simple path indefinitely in a finite forest. Doubling capacities transfers this contradiction to the primitive vector. For the family, start with ray 111 or its split E graph. Replacing a unique boundary vertex by a bulk vertex with three new leaves adds two parties. Coarsening recovers the old vector and tight subadditivity preserves extremality. Subtracting a small multiple of a weighting in the same cell shows that its span is a line. A tree with that span would yield a positive multiple of the forbidden vector.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeTopologyRefutation.claim`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeTopologyRefutation.result`
- Dependency: [D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/AllNRefutation](InfiniteTreeRefutation/AllNRefutation.md)
- Dependency: [D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/FiniteGraphRealization](InfiniteTreeRefutation/FiniteGraphRealization.md)
- Dependency: [D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/GenericTripleSplit](InfiniteTreeRefutation/GenericTripleSplit.md)
- Dependency: [D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/Ray207/Primitive](InfiniteTreeRefutation/Ray207/Primitive.md)
