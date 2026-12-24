# Finite cliques and omega-limit-point compactness in Feldman–Wilce Remark 2

## Abstract

The lower-set topology on the naturals refutes the necessity of omega-limit-point compactness for finite cliques.

**Definition 1.1 (The finite clique property).**

$$\forall u \in UniverseLevel,\; \forall X \in Type_{u},\; \forall t \in TopologicalSpace\left(X\right),\; FiniteCliqueProperty\left(X, t\right) \Leftrightarrow \left(\forall R \in X \to \left(X \to Prop\right),\; Symm\left(R\right) \Rightarrow \left(\left(\forall y \in X,\; \neg R\left(y, y\right)\right) \Rightarrow \left(IsClosed\left(t, \{p: X \times X \mid R\left(p.1, p.2\right)\}\right) \Rightarrow \left(\forall A \in Set\left(X\right),\; Pairwise\left(A, R\right) \Rightarrow Finite\left(A\right)\right)\right)\right)\right)$$

*Formalization.* `D5/S3/Topology/Separation/FeldmanWilceRemarkTwo.FiniteCliqueProperty` (`✓ std3`).

*Citation.* David V. Feldman and Alexander Wilce (2026). *A Note on Compactness and Clique Size*. DOI: [10.48550/arXiv.2608.13320](https://doi.org/10.48550/arXiv.2608.13320). URL: <https://arxiv.org/abs/2608.13320>.

*Commentary.*

The quantifier ranges over all binary relations on X. A relation must be symmetric, irreflexive and closed as a subset of the entire product X times X, including its diagonal. Every subset A of X whose distinct points are pairwise related must be finite.

**Definition 1.2 (Omega-limit points).**

$$\forall u \in UniverseLevel,\; \forall X \in Type_{u},\; \forall t \in TopologicalSpace\left(X\right),\; \forall x \in X,\; \forall A \in Set\left(X\right),\; IsOmegaLimitPoint\left(t, x, A\right) \Leftrightarrow \left(\forall U \in Set\left(X\right),\; U \in nhds\left(t, x\right) \Rightarrow Infinite\left(inter\left(U, A\right)\right)\right)$$

*Formalization.* `D5/S3/Topology/Separation/FeldmanWilceRemarkTwo.IsOmegaLimitPoint` (`✓ std3`).

*Citation.* David V. Feldman and Alexander Wilce (2026). *A Note on Compactness and Clique Size*. DOI: [10.48550/arXiv.2608.13320](https://doi.org/10.48550/arXiv.2608.13320). URL: <https://arxiv.org/abs/2608.13320>.

*Commentary.*

Every neighborhood of x in the topology t meets A in infinitely many points. Using all neighborhoods gives the same condition as using open neighborhoods, since each neighborhood contains an open one and infinitude is preserved under supersets.

**Definition 1.3 (Omega-limit-point compactness).**

$$\forall u \in UniverseLevel,\; \forall X \in Type_{u},\; \forall t \in TopologicalSpace\left(X\right),\; OmegaLimitPointCompact\left(X, t\right) \Leftrightarrow \left(\forall A \in Set\left(X\right),\; Infinite\left(A\right) \Rightarrow \left(\exists x \in X,\; IsOmegaLimitPoint\left(t, x, A\right)\right)\right)$$

*Formalization.* `D5/S3/Topology/Separation/FeldmanWilceRemarkTwo.OmegaLimitPointCompact` (`✓ std3`).

*Citation.* David V. Feldman and Alexander Wilce (2026). *A Note on Compactness and Clique Size*. DOI: [10.48550/arXiv.2608.13320](https://doi.org/10.48550/arXiv.2608.13320). URL: <https://arxiv.org/abs/2608.13320>.

*Commentary.*

Every infinite subset A of X has an omega-limit point x in the ambient space X. The point may lie outside A.

**Definition 1.4 (The necessity question in Remark 2).**

$$\forall u \in UniverseLevel,\; OmegaLimitPointCompactNecessaryQuestion^{u} \Leftrightarrow \left(\forall X \in Type_{u},\; \forall t \in TopologicalSpace\left(X\right),\; FiniteCliqueProperty\left(X, t\right) \Rightarrow OmegaLimitPointCompact\left(X, t\right)\right)$$

*Formalization.* `D5/S3/Topology/Separation/FeldmanWilceRemarkTwo.OmegaLimitPointCompactNecessaryQuestion` (`✓ std3`).

*Citation.* David V. Feldman and Alexander Wilce (2026). *A Note on Compactness and Clique Size*. DOI: [10.48550/arXiv.2608.13320](https://doi.org/10.48550/arXiv.2608.13320). URL: <https://arxiv.org/abs/2608.13320>.

*Commentary.*

The first question of Remark 2 asks whether the finite clique property implies omega-limit-point compactness for arbitrary spaces. At each universe level u the proposition quantifies over all carriers in Type u and all topologies on each carrier, with no separation hypothesis.

**Theorem 1.5 (The finite clique property does not imply omega-limit-point compactness).**

$$\neg OmegaLimitPointCompactNecessaryQuestion^{0}$$

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Separation/FeldmanWilceRemarkTwo.not_finiteCliqueProperty_imp_omegaLimitPointCompact` (`✓ std3`). ∎

*Resolves.* `Problems/feldman-wilce-remark-two-omega-limit-point-compactness` (refuted) by `D5/S3/Topology/Separation/FeldmanWilceRemarkTwo.not_finiteCliqueProperty_imp_omegaLimitPointCompact`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"feldman-wilce-remark-two-omega-limit-point-compactness","declaration_gid":"D5/S3/Topology/Separation/FeldmanWilceRemarkTwo.not_finiteCliqueProperty_imp_omegaLimitPointCompact","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* David V. Feldman and Alexander Wilce (2026). *A Note on Compactness and Clique Size*. DOI: [10.48550/arXiv.2608.13320](https://doi.org/10.48550/arXiv.2608.13320). URL: <https://arxiv.org/abs/2608.13320>.

*Commentary.*

Use the natural numbers with the lower-set topology. The initial segment through n is a finite open neighborhood of n. It excludes n as an omega-limit point of the infinite whole space. Distinct natural numbers are separated by the initial segment through the smaller number, so the space is T0. The points zero and one are distinct with zero specializing to one, which rules out T1.

If a relation closed in the product contains (i,j), it contains the closure of that singleton. Each coordinate specializes to k, the maximum of i and j, so the diagonal point (k,k) lies in that closure. Irreflexivity forbids (k,k), forcing the relation to be empty. Its cliques therefore have at most one point. This space lies in Type 0 and refutes the universal implication there.

## References

- Truth anchor: `D5/S3/Topology/Separation/FeldmanWilceRemarkTwo.FiniteCliqueProperty`
- Truth anchor: `D5/S3/Topology/Separation/FeldmanWilceRemarkTwo.IsOmegaLimitPoint`
- Truth anchor: `D5/S3/Topology/Separation/FeldmanWilceRemarkTwo.OmegaLimitPointCompact`
- Truth anchor: `D5/S3/Topology/Separation/FeldmanWilceRemarkTwo.OmegaLimitPointCompactNecessaryQuestion`
- Truth anchor: `D5/S3/Topology/Separation/FeldmanWilceRemarkTwo.not_finiteCliqueProperty_imp_omegaLimitPointCompact`
