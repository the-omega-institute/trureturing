# Kumar–Sharma equality for regular connected graphs

## Abstract

Total centred deletion energy on regular connected graphs.

**Definition 1.1 (Nuclear norm of a real symmetric matrix).**

$$\forall (\iota:Type), [\operatorname{Fintype}\left(\iota\right)], [\operatorname{DecidableEq}\left(\iota\right)], \forall (X:\operatorname{Matrix}\left(\iota, \iota, \mathbb{R}\right)), \forall (hX:\operatorname{IsHermitian}\left(X\right)), \operatorname{nuclearNorm}\left(hX\right) = \sum_{i : \iota} \left|\operatorname{eigenvalues}\left(hX, i\right)\right|$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/KumarSharmaCentredEnergy.nuclearNorm` (`✓ std3`).

*Citation.* Ravinder Kumar; Piyush Sharma (2026). *Local energy and vertex deletion for A_alpha-matrices*. DOI: [10.48550/arXiv.2610.24517](https://doi.org/10.48550/arXiv.2610.24517). URL: <https://arxiv.org/abs/2610.24517v1>.

*Commentary.*

The real eigenvalues are enumerated with their multiplicities.

**Definition 1.2 (Centred adjacency and degree mixture).**

$$\forall (V:Type), [\operatorname{Fintype}\left(V\right)], [\operatorname{DecidableEq}\left(V\right)], \forall (G:\operatorname{SimpleGraph}\left(V\right)), [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)], \forall (\alpha:\mathbb{R}), \operatorname{centredMatrix}\left(G, \alpha\right) = \alpha \cdot \operatorname{degMatrix}\left(G, \mathbb{R}\right) + (1-\alpha) \cdot \operatorname{adjMatrix}\left(G, \mathbb{R}\right) - (\alpha \cdot \operatorname{averageDegree}\left(G\right)) \cdot 1$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/KumarSharmaCentredEnergy.centredMatrix` (`✓ std3`).

*Citation.* Ravinder Kumar; Piyush Sharma (2026). *Local energy and vertex deletion for A_alpha-matrices*. DOI: [10.48550/arXiv.2610.24517](https://doi.org/10.48550/arXiv.2610.24517). URL: <https://arxiv.org/abs/2610.24517v1>.

*Commentary.*

The shift scales the identity matrix by the mixture parameter times the average degree. The average degree is twice the edge count divided by the vertex count in the reals, with Lean's division by zero giving zero.

**Definition 1.3 (Centred energy).**

$$\forall (V:Type), [\operatorname{Fintype}\left(V\right)], [\operatorname{DecidableEq}\left(V\right)], \forall (G:\operatorname{SimpleGraph}\left(V\right)), [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)], \forall (\alpha:\mathbb{R}), \operatorname{centredEnergy}\left(G, \alpha\right) = \operatorname{nuclearNorm}\left(\operatorname{centredMatrix_{hermitian}}\left(G, \alpha\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/KumarSharmaCentredEnergy.centredEnergy` (`✓ std3`).

*Citation.* Ravinder Kumar; Piyush Sharma (2026). *Local energy and vertex deletion for A_alpha-matrices*. DOI: [10.48550/arXiv.2610.24517](https://doi.org/10.48550/arXiv.2610.24517). URL: <https://arxiv.org/abs/2610.24517v1>.

*Commentary.*

The nuclear norm takes the Hermitian proof for the centred matrix.

**Definition 1.4 (Induced vertex deletion).**

$$\forall (V:Type), \forall (G:\operatorname{SimpleGraph}\left(V\right)), \forall (v:V), \operatorname{deleteVertex}\left(G, v\right) = \operatorname{induce}\left(G, \{ u \in V \mid u \ne v \}\right)$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/KumarSharmaCentredEnergy.deleteVertex` (`✓ std3`).

*Citation.* Ravinder Kumar; Piyush Sharma (2026). *Local energy and vertex deletion for A_alpha-matrices*. DOI: [10.48550/arXiv.2610.24517](https://doi.org/10.48550/arXiv.2610.24517). URL: <https://arxiv.org/abs/2610.24517v1>.

*Commentary.*

The induced graph excludes the chosen vertex and retains all edges between the remaining vertices.

**Definition 1.5 (Total centred deletion energy).**

$$\forall (V:Type), [\operatorname{Fintype}\left(V\right)], [\operatorname{DecidableEq}\left(V\right)], \forall (G:\operatorname{SimpleGraph}\left(V\right)), [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)], \forall (\alpha:\mathbb{R}), \operatorname{totalCentredDeletionEnergy}\left(G, \alpha\right) = \sum_{v : V} (\operatorname{centredEnergy}\left(G, \alpha\right) - \operatorname{centredEnergy}\left(\operatorname{deleteVertex}\left(G, v\right), \alpha\right))$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/KumarSharmaCentredEnergy.totalCentredDeletionEnergy` (`✓ std3`).

*Citation.* Ravinder Kumar; Piyush Sharma (2026). *Local energy and vertex deletion for A_alpha-matrices*. DOI: [10.48550/arXiv.2610.24517](https://doi.org/10.48550/arXiv.2610.24517). URL: <https://arxiv.org/abs/2610.24517v1>.

*Commentary.*

Each retained graph uses its own edge count and order to compute its average degree.

**Theorem 1.6 (Equality occurs exactly at order two).**

$$\forall (V:Type), [\operatorname{Fintype}\left(V\right)], [\operatorname{DecidableEq}\left(V\right)], \forall (G:\operatorname{SimpleGraph}\left(V\right)), [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)], \forall (\alpha:\mathbb{R}), \forall (r:\mathbb{N}), 0 < \alpha \Rightarrow \left(\alpha < 1 \Rightarrow \left(\operatorname{Connected}\left(G\right) \Rightarrow \left(\operatorname{IsRegularOfDegree}\left(G, r\right) \Rightarrow \left(2 \le \operatorname{card}\left(V\right) \Rightarrow \left(\operatorname{totalCentredDeletionEnergy}\left(G, \alpha\right) = 2 \operatorname{centredEnergy}\left(G, \alpha\right) \Leftrightarrow \operatorname{card}\left(V\right) = 2\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/KumarSharmaCentredEnergy.result` (`✓ std3`). ∎

*Resolves.* `Problems/kumar-sharma-2026-total-centred-regular-equality` (proved) by `D5/S3/Combinatorics/SpectralGraph/KumarSharmaCentredEnergy.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"kumar-sharma-2026-total-centred-regular-equality","declaration_gid":"D5/S3/Combinatorics/SpectralGraph/KumarSharmaCentredEnergy.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Ravinder Kumar; Piyush Sharma (2026). *Local energy and vertex deletion for A_alpha-matrices*. DOI: [10.48550/arXiv.2610.24517](https://doi.org/10.48550/arXiv.2610.24517). URL: <https://arxiv.org/abs/2610.24517v1>.

*Commentary.*

For a graph of order n, the zero-extended deletion matrices sum to the source adjacency scaled by (n−2)(1−α). Equality forces its spectral sign to commute with each deletion matrix. The deletion row sums exclude zero eigenvalues and identify the single possible negative eigenvalue. The negative projector equations rule out induced three-vertex paths. Completeness and the eigenvalue −1 then exclude orders above two. At order two every deletion is a singleton.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/KumarSharmaCentredEnergy.centredEnergy`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/KumarSharmaCentredEnergy.centredMatrix`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/KumarSharmaCentredEnergy.deleteVertex`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/KumarSharmaCentredEnergy.nuclearNorm`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/KumarSharmaCentredEnergy.result`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/KumarSharmaCentredEnergy.totalCentredDeletionEnergy`
- Dependency: [D5/S3/Combinatorics/Graph/SubgroupGenerating/CyclicExtensionRefutation](../Graph/SubgroupGenerating/CyclicExtensionRefutation.md)
