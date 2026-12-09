# Kirchhoff eigenfunction extrema on finite metric trees

## Abstract

Every opposite extremum pair of a first positive real Kirchhoff eigenfunction realizes the diameter of a finite metric tree admitting a diametral spine.

**Definition 1.1 (The real L² Kirchhoff Laplacian).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Question92.kirchhoffLaplacian`

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Question92.kirchhoffLaplacian` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Santiago Pineda Montoya; Edisson Gallego González; Jaiberth Porras Barrera; Johan Heriberto Rúa Muñoz (2026). *When the branches fit inside the diameter: extremal entries of Fiedler vectors on trees*. DOI: [10.48550/arXiv.2612.02764](https://doi.org/10.48550/arXiv.2612.02764). URL: <https://arxiv.org/abs/2612.02764v1>.

*Commentary.*

Take a finite simple tree with positive lengths on its unoriented edges. The space has one real Lebesgue L² factor on each closed edge interval. A domain representative has a common vertex value, absolutely continuous edge values and first derivatives, square-integrable second derivatives, and zero sum of outward first derivatives at every vertex. The operator takes the negative second derivative on each edge. The representative independence follows from the edgewise almost-everywhere equality and continuity of the value and derivative.

**Theorem 1.2 (Positive operator eigenvalues).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Question92.l2PositiveSpectrum_eq_operator`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Question92.l2PositiveSpectrum_eq_operator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Santiago Pineda Montoya; Edisson Gallego González; Jaiberth Porras Barrera; Johan Heriberto Rúa Muñoz (2026). *When the branches fit inside the diameter: extremal entries of Fiedler vectors on trees*. DOI: [10.48550/arXiv.2612.02764](https://doi.org/10.48550/arXiv.2612.02764). URL: <https://arxiv.org/abs/2612.02764v1>.

*Commentary.*

The positive spectrum predicate is precisely the set of positive real scalars admitting a nonzero L² eigenvector in the given domain.

**Theorem 1.3 (Existence of a least positive eigenvalue).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Question92.diametral_tree_exists_first_l2_eigenvalue`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Question92.diametral_tree_exists_first_l2_eigenvalue` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Santiago Pineda Montoya; Edisson Gallego González; Jaiberth Porras Barrera; Johan Heriberto Rúa Muñoz (2026). *When the branches fit inside the diameter: extremal entries of Fiedler vectors on trees*. DOI: [10.48550/arXiv.2612.02764](https://doi.org/10.48550/arXiv.2612.02764). URL: <https://arxiv.org/abs/2612.02764v1>.

*Commentary.*

Assume an isometric copy of the closed interval [0,D], with D positive, bounds all graph-point distances by D and contains every vertex of degree at least three. The set of positive real L² Kirchhoff eigenvalues has a least element.

**Theorem 1.4 (Question 9.2 for finite metric trees).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Question92.first_l2_kirchhoff_eigenfunction_all_extrema`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Question92.first_l2_kirchhoff_eigenfunction_all_extrema` (`✓ std3`). ∎

*Resolves.* `Problems/pineda-etal-2026-question-9-2-metric-tree-kirchhoff` (proved) by `D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Question92.first_l2_kirchhoff_eigenfunction_all_extrema`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"pineda-etal-2026-question-9-2-metric-tree-kirchhoff","declaration_gid":"D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Question92.first_l2_kirchhoff_eigenfunction_all_extrema","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Santiago Pineda Montoya; Edisson Gallego González; Jaiberth Porras Barrera; Johan Heriberto Rúa Muñoz (2026). *When the branches fit inside the diameter: extremal entries of Fiedler vectors on trees*. DOI: [10.48550/arXiv.2612.02764](https://doi.org/10.48550/arXiv.2612.02764). URL: <https://arxiv.org/abs/2612.02764v1>.

*Commentary.*

For every such finite tree and diametral interval, every nonzero real L² eigenfunction at the least positive eigenvalue and every pair of points attaining its global maximum and global minimum have distance equal to the diameter of the actual glued graph. Graph values are the continuous domain representative including all vertex traces. All pairs are quantified, including ties and every vector in a possibly multiple first eigenspace. The metric is the least length of chains of closed edge segments. The proof identifies the positive operator eigenvalues with the classical spectrum using both directions of the mode correspondence. Off-spine components become separately indexed pendants of lengths at most the minimum of the two distances along the spine to its ends. Below π/D the shooting transfer alternates rotations and pendant shears, and endpoint comparison characterizes equality at tied extrema. The attachment-free interval and the resonant midpoint star at π/D are handled by their own trace and coefficient calculations. The pointwise and distance-preserving maps transfer the result back to the original graph, retaining arbitrary subdivisions and orientations. The domain is the one-dimensional absolutely continuous representative characterization of the Sobolev domain. The checked theorem uses the least positive real eigenvalue. A separate distributional H² characterization and a spectral-theoretic proof of nonnegativity or self-adjointness are outside the checked claims.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Question92.diametral_tree_exists_first_l2_eigenvalue`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Question92.first_l2_kirchhoff_eigenfunction_all_extrema`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Question92.kirchhoffLaplacian`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Question92.l2PositiveSpectrum_eq_operator`
