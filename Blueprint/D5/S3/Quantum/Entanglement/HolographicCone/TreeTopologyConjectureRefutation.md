# A counterexample to the tree topology conjecture

## Abstract

Six-party holographic extreme ray #111 admits no finite tree realization, refuting Conjecture (C3).

A model has finitely many vertices, symmetric nonnegative real capacities and no self-edges. A partial labeling assigns boundary colors to vertices and covers every color, including the purifier. The entropy of a coalition is the least capacity of a cut containing precisely the boundary vertices whose colors occur in that coalition. Purity identifies complementary coalitions.

A tree model has a connected acyclic topology on its full vertex set containing every positive-capacity edge. Edges of the topology may have zero capacity.

$$
\forall N: \mathbb{N}, \forall G: \operatorname{GraphModel}\left(N\right), \operatorname{IsTreeModel}\left(G\right) \Leftrightarrow (\exists T: \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(\operatorname{numVerts}\left(G\right)\right)\right), \operatorname{IsTree}\left(T\right) \land \operatorname{support}\left(G\right) \le T)
$$

Nowhere-zero means strict positivity on each nonempty proper coalition. Extremality means that the vector is holographic and that in every decomposition into two holographic vectors, both summands are nonnegative scalar multiples of the original vector.

**Definition 1.1 (Conjecture (C3) of Hernández-Cuenca, Hubeny and Rota).**

$$claim \Leftrightarrow (\forall N: \mathbb{N}, \forall S: \operatorname{Finset}\left(\operatorname{Fin}\left(N+1\right)\right)\to\mathbb{R}, 1 \leq N \to \operatorname{IsNowhereZero}\left(N, S\right) \to \operatorname{IsExtremeRayHEC}\left(N, S\right) \to \exists T: \operatorname{GraphModel}\left(N\right), \operatorname{IsTreeModel}\left(T\right) \land (\forall X: \operatorname{Finset}\left(\operatorname{Fin}\left(N+1\right)\right), \operatorname{entropy}\left(T, X\right) = S\left(X\right)))$$

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/TreeTopologyConjectureRefutation.claim` (`✓ std3`).

*Citation.* Sergio Hernández-Cuenca, Veronika E. Hubeny and Massimiliano Rota (2022). *The holographic entropy cone from marginal independence*. DOI: [10.1007/JHEP09(2022)190](https://doi.org/10.1007/JHEP09(2022)190). URL: <https://arxiv.org/abs/2204.00075v1>.

*Commentary.*

Section 6.2 asks whether every nowhere-zero extreme ray of the holographic entropy cone admits a graph model with tree topology. The claim ranges over every positive number of parties and imposes the entropy equality for every coalition, including the purifier.

**Theorem 1.2 (Six-party ray #111 refutes Conjecture (C3)).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/TreeTopologyConjectureRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/hernandez-cuenca-hubeny-rota-2022-c3-tree-topology-refutation` (refuted) by `D5/S3/Quantum/Entanglement/HolographicCone/TreeTopologyConjectureRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"hernandez-cuenca-hubeny-rota-2022-c3-tree-topology-refutation","declaration_gid":"D5/S3/Quantum/Entanglement/HolographicCone/TreeTopologyConjectureRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Temple He, Veronika E. Hubeny and Massimiliano Rota (2025). *Algorithmic construction of SSA-compatible extreme rays of the subadditivity cone and the N=6 solution*. DOI: [10.1007/JHEP06(2025)055](https://doi.org/10.1007/JHEP06(2025)055). URL: <https://arxiv.org/abs/2412.15364v3>.

*Commentary.*

The published four-cycle graph realizes ray #111. Tight subadditivity equations determine the ray up to a scalar, which proves extremality in the subadditivity cone and hence in the holographic entropy cone. In a putative tree realization, the smallest minimum cut for each coalition gives each vertex a Boolean signature. The full-coalition cut has zero capacity, so the proof can work inside its side. Tight cut inequalities constrain the signatures and their contacts with singleton sides. A finite certificate bounds the color sets reachable through coalition components and excludes every signature at the root of a finite bulk tree. The obstruction applies at arbitrary vertex count and arbitrary nonnegative real capacities.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/TreeTopologyConjectureRefutation.claim`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/TreeTopologyConjectureRefutation.result`
- Dependency: [D5/S3/Quantum/Entanglement/HolographicCone/TreeRefutation/CutTheory](TreeRefutation/CutTheory.md)
- Dependency: [D5/S3/Quantum/Entanglement/HolographicCone/TreeRefutation/DpllChecker](TreeRefutation/DpllChecker.md)
- Dependency: [D5/S3/Quantum/Entanglement/HolographicCone/TreeRefutation/GraphModel](TreeRefutation/GraphModel.md)
- Dependency: [D5/S3/Quantum/Entanglement/HolographicCone/TreeRefutation/RayWitness](TreeRefutation/RayWitness.md)
