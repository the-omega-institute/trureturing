# The signed common-anchor angle grid

## Abstract

Constancy of the signed common-anchor angle criterion on the complement of a rational π grid.

**Definition 1.1 (The angle grid).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/CommonAnchorSignAngleGrid.angleGrid`

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/CommonAnchorSignAngleGrid.angleGrid` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jonas Michel, Fearghal O’Donncha and Biswajit Basu (2026). *Spectral-Angle Realizability in Topology-Constrained Matrix Families*. DOI: [10.48550/arXiv.2612.12926](https://doi.org/10.48550/arXiv.2612.12926). URL: <https://arxiv.org/html/2612.12926v1>.

*Commentary.*

For each natural number N, the grid is the set of all real angles kπ/d with natural numbers d and k satisfying 0 < d ≤ N and 0 ≤ k ≤ d. It includes both endpoints when N > 0 and is empty when N = 0.

**Definition 1.2 (The signed angle criterion).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/CommonAnchorSignAngleGrid.signedAngleCriterion`

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/CommonAnchorSignAngleGrid.signedAngleCriterion` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jonas Michel, Fearghal O’Donncha and Biswajit Basu (2026). *Spectral-Angle Realizability in Topology-Constrained Matrix Families*. DOI: [10.48550/arXiv.2612.12926](https://doi.org/10.48550/arXiv.2612.12926). URL: <https://arxiv.org/html/2612.12926v1>.

*Commentary.*

For any index type, take s and c real and take b and a to be real-valued functions on that type. The criterion requires both an imaginary sign condition and at least one of four real-cap alternatives.

If s ≠ 0, some j must satisfy b_j s > 0. If s = 0, either every b_j is zero or a positive b_j and a negative b_k both occur.

The real-cap alternatives are (1) s = 0 and c > 0, (2) some j has b_j s > 0 and b_j(c b_j − a_j s) > 0, (3) some j has b_j = 0 and a_j < 0, or (4) some j and k have b_j > 0 > b_k and −a_j b_k + a_k b_j < 0.

**Theorem 1.3 (Constancy on a grid cell).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/CommonAnchorSignAngleGrid.signed_angle_criterion_iff_on_grid_cell`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/CommonAnchorSignAngleGrid.signed_angle_criterion_iff_on_grid_cell` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jonas Michel, Fearghal O’Donncha and Biswajit Basu (2026). *Spectral-Angle Realizability in Topology-Constrained Matrix Families*. DOI: [10.48550/arXiv.2612.12926](https://doi.org/10.48550/arXiv.2612.12926). URL: <https://arxiv.org/html/2612.12926v1>.

*Commentary.*

Fix any natural N, any index type and natural frequencies q_j ≤ N. Fix a real coefficient σ_N and one real coefficient σ_j for each index. At angle θ set s = sin(Nθ), c = σ_N cos(Nθ), b_j = σ_j sin(q_j θ) and a_j = σ_N σ_j cos(q_j θ). For any preconnected subset U of (0,π) disjoint from the grid, and any x and y in U, the criterion at x holds if and only if it holds at y. This covers arbitrary real coefficients, including zero, and allows the index type to be empty.

For each positive d ≤ N, a zero of sin(dθ) in (0,π) gives θ = kπ/d with an integer k between 0 and d. This is a grid point. On U the intermediate value theorem therefore keeps the sign of sin(dθ) constant. Sine subtraction reduces c b_j − a_j s and −a_j b_k + a_k b_j to fixed multiples of sines with frequencies q_j − N and q_j − q_k. The same argument applies to their absolute frequencies, using oddness for negative frequencies and the identically zero sine at frequency zero.

For a test that compares a cosine when the corresponding sine factor vanishes, positive frequency and a nonzero multiplier make the sine equality false throughout U. At zero frequency the cosine is one, and at a zero sine multiplier the tested cosine term is zero. These cases preserve every test in the criterion. The equivalence applies within each open cell, with interior grid points evaluated individually by the criterion.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CommonAnchorSignAngleGrid.angleGrid`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CommonAnchorSignAngleGrid.signedAngleCriterion`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CommonAnchorSignAngleGrid.signed_angle_criterion_iff_on_grid_cell`
