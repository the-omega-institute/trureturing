# Fixed-source H-chromatic spanning

## Abstract

Fix the source graph and vary the target in the H-chromatic labeling sum, allowing loops in both graphs.

**Definition 1.1 (Undirected graph with possible loops).**

$$\operatorname{LoopedGraph}\left(V\right) : \operatorname{Type}\left(\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource.LoopedGraph` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Shao Yuan Lin; Laura Pierson (2025). *Distinguishability and linear independence for H-chromatic symmetric functions*. DOI: [10.48550/arXiv.2511.08665](https://doi.org/10.48550/arXiv.2511.08665). URL: <https://arxiv.org/abs/2511.08665v1>.

*Commentary.*

A symmetric adjacency relation records each adjacent pair, including diagonal pairs.

**Definition 1.2 (H-chromatic labeling sum).**

$$\operatorname{hChromatic}\left(G, H\right) : \operatorname{MvPolynomial}\left(\operatorname{Fin}\left(n\right), \mathbb{Q}\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource.hChromatic` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Shao Yuan Lin; Laura Pierson (2025). *Distinguishability and linear independence for H-chromatic symmetric functions*. DOI: [10.48550/arXiv.2511.08665](https://doi.org/10.48550/arXiv.2511.08665). URL: <https://arxiv.org/abs/2511.08665v1>.

*Commentary.*

Each adjacency-preserving map contributes the product of the variables assigned to its vertex images, summed over all bijective target labelings.

**Definition 1.3 (Fixed-source spanning family).**

$$\operatorname{HasSpanningFamily}\left(G\right) \iff \exists H : \operatorname{Partition}\left(n\right) \to \operatorname{LoopedGraph}\left(\operatorname{Fin}\left(n\right)\right), \operatorname{span}\left(\operatorname{range}\left(p \mapsto \operatorname{hChromatic}\left(G, \operatorname{H}\left(p\right)\right)\right)\right) = \operatorname{symmetricDegree}\left(n\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource.HasSpanningFamily` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Shao Yuan Lin; Laura Pierson (2025). *Distinguishability and linear independence for H-chromatic symmetric functions*. DOI: [10.48550/arXiv.2511.08665](https://doi.org/10.48550/arXiv.2511.08665). URL: <https://arxiv.org/abs/2511.08665v1>.

*Commentary.*

Use one target of the same order as the source for each partition. The labeling sums must span the homogeneous symmetric polynomials of that degree.

**Theorem 1.4 (Homogeneity and symmetry of the labeling sum).**

$$\operatorname{hChromatic}\left(G, H\right) \in \operatorname{symmetricDegree}\left(n\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource.hChromatic_mem_symmetricDegree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shao Yuan Lin; Laura Pierson (2025). *Distinguishability and linear independence for H-chromatic symmetric functions*. DOI: [10.48550/arXiv.2511.08665](https://doi.org/10.48550/arXiv.2511.08665). URL: <https://arxiv.org/abs/2511.08665v1>.

*Commentary.*

Each monomial uses one variable per source vertex. Renaming variables permutes the target labelings.

**Theorem 1.5 (An isolated source vertex supplies a power-sum factor).**

$$\operatorname{IsIsolated}\left(G, v\right) \longrightarrow \operatorname{hChromatic}\left(G, H\right) = p_{1} \operatorname{hChromatic}\left(\operatorname{delete}\left(G, v\right), H\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource.hChromatic_of_isolated` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shao Yuan Lin; Laura Pierson (2025). *Distinguishability and linear independence for H-chromatic symmetric functions*. DOI: [10.48550/arXiv.2511.08665](https://doi.org/10.48550/arXiv.2511.08665). URL: <https://arxiv.org/abs/2511.08665v1>.

*Commentary.*

Its image can be chosen independently of the restricted homomorphism. The sum over its image gives the first power sum for every labeling.

**Theorem 1.6 (An isolated source vertex obstructs spanning).**

$$3 \le n \land \operatorname{IsIsolated}\left(G, v\right) \longrightarrow \neg \operatorname{HasSpanningFamily}\left(G\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource.not_hasSpanningFamily_of_isolated` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shao Yuan Lin; Laura Pierson (2025). *Distinguishability and linear independence for H-chromatic symmetric functions*. DOI: [10.48550/arXiv.2511.08665](https://doi.org/10.48550/arXiv.2511.08665). URL: <https://arxiv.org/abs/2511.08665v1>.

*Commentary.*

Evaluation at the variables 1, 1, -2 and zeros annihilates every such labeling sum. The power sum of degree at least three evaluates to a nonzero value.

**Theorem 1.7 (Exact ordinary monomial coefficient).**

$$\operatorname{coeff}\left(\operatorname{hChromatic}\left(G, H\right), \operatorname{representativeExponent}\left(n, p\right)\right) = \operatorname{monomialScale}\left(n, p\right) \operatorname{fiberRow}\left(G, H, p\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource.coeff_hChromatic_eq_scale_mul_fiberRow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shao Yuan Lin; Laura Pierson (2025). *Distinguishability and linear independence for H-chromatic symmetric functions*. DOI: [10.48550/arXiv.2511.08665](https://doi.org/10.48550/arXiv.2511.08665). URL: <https://arxiv.org/abs/2511.08665v1>.

*Commentary.*

Permuting the unused labels and the labels of each equal positive exponent gives the factorial scaling of the homomorphism count.

**Definition 1.8 (Partition coordinates for the symmetric subspace).**

$$\operatorname{LinearEquiv}\left(\operatorname{symmetricDegree}\left(n\right), \operatorname{Partition}\left(n\right) \to \mathbb{Q}\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource.partitionCoordinateEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Shao Yuan Lin; Laura Pierson (2025). *Distinguishability and linear independence for H-chromatic symmetric functions*. DOI: [10.48550/arXiv.2511.08665](https://doi.org/10.48550/arXiv.2511.08665). URL: <https://arxiv.org/abs/2511.08665v1>.

*Commentary.*

Exponents of degree n are in the same permutation orbit precisely when their positive parts agree as a multiset. A coefficient on one representative determines all coefficients in its orbit.

**Theorem 1.9 (Spanning in fiber counts).**

$$\operatorname{HasSpanningFamily}\left(G\right) \iff \exists H : \operatorname{Partition}\left(n\right) \to \operatorname{LoopedGraph}\left(\operatorname{Fin}\left(n\right)\right), \operatorname{span}\left(\operatorname{range}\left(p \mapsto \operatorname{fiberRow}\left(G, \operatorname{H}\left(p\right)\right)\right)\right) = \operatorname{univ}\left(\operatorname{Partition}\left(n\right) \to \mathbb{Q}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource.hasSpanningFamily_iff_fiberRow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shao Yuan Lin; Laura Pierson (2025). *Distinguishability and linear independence for H-chromatic symmetric functions*. DOI: [10.48550/arXiv.2511.08665](https://doi.org/10.48550/arXiv.2511.08665). URL: <https://arxiv.org/abs/2511.08665v1>.

*Commentary.*

The coefficients of the labeling sum are obtained by applying an invertible diagonal scaling to the fiber counts.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource.HasSpanningFamily`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource.LoopedGraph`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource.coeff_hChromatic_eq_scale_mul_fiberRow`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource.hChromatic`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource.hChromatic_mem_symmetricDegree`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource.hChromatic_of_isolated`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource.hasSpanningFamily_iff_fiberRow`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource.not_hasSpanningFamily_of_isolated`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource.partitionCoordinateEquiv`
- Dependency: [D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning](LinPiersonSpanning.md)
