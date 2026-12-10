# Spectral angles with prescribed common-anchor signs

## Abstract

Spectral angles with prescribed common-anchor signs

**Definition 1.1 (Edge signs).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/CommonAnchorPrescribedSignAngles.IsEdgeSign`

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/CommonAnchorPrescribedSignAngles.IsEdgeSign` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jonas Michel, Fearghal O’Donncha and Biswajit Basu (2026). *Spectral-Angle Realizability in Topology-Constrained Matrix Families*. DOI: [10.48550/arXiv.2612.12926](https://doi.org/10.48550/arXiv.2612.12926). URL: <https://arxiv.org/html/2612.12926v1>.

*Commentary.*

A real u is an edge sign exactly when u = 1 or u = −1.

**Definition 1.2 (Prescribed signs on native matrices).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/CommonAnchorPrescribedSignAngles.SignedSupport`

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/CommonAnchorPrescribedSignAngles.SignedSupport` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jonas Michel, Fearghal O’Donncha and Biswajit Basu (2026). *Spectral-Angle Realizability in Topology-Constrained Matrix Families*. DOI: [10.48550/arXiv.2612.12926](https://doi.org/10.48550/arXiv.2612.12926). URL: <https://arxiv.org/html/2612.12926v1>.

*Commentary.*

For every n, return set T and real shift and return sign families, a real (n+1)-square matrix has SignedSupport when it has ExactSupport T, every shift entry A[dst,src] with src+1=dst has positive product with shift[src], and every permitted return to vertex zero has positive product with ret[src].

**Definition 1.3 (Cycle signs).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/CommonAnchorPrescribedSignAngles.cycleSign`

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/CommonAnchorPrescribedSignAngles.cycleSign` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jonas Michel, Fearghal O’Donncha and Biswajit Basu (2026). *Spectral-Angle Realizability in Topology-Constrained Matrix Families*. DOI: [10.48550/arXiv.2612.12926](https://doi.org/10.48550/arXiv.2612.12926). URL: <https://arxiv.org/html/2612.12926v1>.

*Commentary.*

For a return from j, multiply ret[j] by the product of shift[k] for k < j. The empty product at the anchor loop is one.

**Theorem 1.4 (Independent positive cycle magnitudes).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/CommonAnchorPrescribedSignAngles.signed_spectrum_iff_cycle_products`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/CommonAnchorPrescribedSignAngles.signed_spectrum_iff_cycle_products` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jonas Michel, Fearghal O’Donncha and Biswajit Basu (2026). *Spectral-Angle Realizability in Topology-Constrained Matrix Families*. DOI: [10.48550/arXiv.2612.12926](https://doi.org/10.48550/arXiv.2612.12926). URL: <https://arxiv.org/html/2612.12926v1>.

*Commentary.*

For every n, return set T omitting Fin.last n, shift and return families with every coordinate an edge sign, and complex z, there exists a real matrix of SignedSupport T with z in its complexified spectrum exactly when there are positive x_j for j in T and positive y with z^(n+1) = Σ_j σ_j x_j z^(n−j) + σ_n y. Here σ is cycleSign.

The native determinant separates all return cycle products. Reading their magnitudes under prescribed signs gives positive x and y. Conversely set every shift to its prescribed sign, every optional return to its sign times x_j, the spanning return to its sign times y, and all forbidden returns to zero. The native determinant then vanishes at z.

**Definition 1.5 (Scalar criterion at an angle).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/CommonAnchorPrescribedSignAngles.AngleCriterion`

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/CommonAnchorPrescribedSignAngles.AngleCriterion` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jonas Michel, Fearghal O’Donncha and Biswajit Basu (2026). *Spectral-Angle Realizability in Topology-Constrained Matrix Families*. DOI: [10.48550/arXiv.2612.12926](https://doi.org/10.48550/arXiv.2612.12926). URL: <https://arxiv.org/html/2612.12926v1>.

*Commentary.*

For N=n+1 and q_j=n−j, put s=sin(Nθ), c=σ_n cos(Nθ), b_j=σ_j sin(q_jθ) and a_j=σ_n σ_j cos(q_jθ). AngleCriterion is signedAngleCriterion(s,c,b,a). Its attainable-sum test requires a b_j with b_j s > 0 for s ≠ 0. For s=0 all b_j vanish or both signs occur. The four additional alternatives are s=0 and c>0, some j with b_j s>0 and b_j(c b_j−a_j s)>0, some j with b_j=0 and a_j<0, or some j,k with b_j>0>b_k and −a_j b_k+a_k b_j<0.

**Theorem 1.6 (Exact prescribed-sign spectral angle criterion).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/CommonAnchorPrescribedSignAngles.signed_spectral_angle`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/CommonAnchorPrescribedSignAngles.signed_spectral_angle` (`✓ std3`). ∎

*Resolves.* `Problems/michel-odonncha-basu-2026-common-anchor-prescribed-signs` (proved) by `D5/S3/Combinatorics/SpectralGraph/CommonAnchorPrescribedSignAngles.signed_spectral_angle` and `D5/S3/Combinatorics/SpectralGraph/CommonAnchorPrescribedSignAngles.signed_spectral_angle_iff_on_grid_cell`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"michel-odonncha-basu-2026-common-anchor-prescribed-signs","declaration_gid":"D5/S3/Combinatorics/SpectralGraph/CommonAnchorPrescribedSignAngles.signed_spectral_angle","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"michel-odonncha-basu-2026-common-anchor-prescribed-signs","declaration_gid":"D5/S3/Combinatorics/SpectralGraph/CommonAnchorPrescribedSignAngles.signed_spectral_angle_iff_on_grid_cell","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Jonas Michel, Fearghal O’Donncha and Biswajit Basu (2026). *Spectral-Angle Realizability in Topology-Constrained Matrix Families*. DOI: [10.48550/arXiv.2612.12926](https://doi.org/10.48550/arXiv.2612.12926). URL: <https://arxiv.org/html/2612.12926v1>.

*Commentary.*

For every n, T omitting Fin.last n, edge sign families shift and ret, every real θ and each real r>0, there exists an actual real matrix of SignedSupport T shift ret with r exp(iθ) in its complexified spectrum exactly when AngleCriterion T shift ret θ holds. The criterion applies also at grid points and with the empty T.

Positive scaling preserves signed support and multiplies the spectrum by the same radius. At unit radius use the independent cycle products. Real and imaginary parts give b · x = s and c − a · x = y, where y is the positive magnitude of the spanning cycle product. Thus the exact scalar equation and strict cap are equivalent to the existence of x and y, and the scalar equivalence supplies the criterion.

**Theorem 1.7 (Native spectrum on an open grid cell).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/CommonAnchorPrescribedSignAngles.signed_spectral_angle_iff_on_grid_cell`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/CommonAnchorPrescribedSignAngles.signed_spectral_angle_iff_on_grid_cell` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jonas Michel, Fearghal O’Donncha and Biswajit Basu (2026). *Spectral-Angle Realizability in Topology-Constrained Matrix Families*. DOI: [10.48550/arXiv.2612.12926](https://doi.org/10.48550/arXiv.2612.12926). URL: <https://arxiv.org/html/2612.12926v1>.

*Commentary.*

For every n, T omitting Fin.last n and prescribed shift and return edge signs, take any preconnected U contained in (0,π) and disjoint from angleGrid(n+1), any θ and φ in U, and any positive real radii r and t. Existence of a real matrix with these prescribed signs and eigenvalue r exp(iθ) is equivalent to existence of a real matrix with the same prescribed signs and eigenvalue t exp(iφ).

Apply signed_spectral_angle separately at the two positive radii. The bounded frequencies q_j ≤ N ensure that signed_angle_criterion_iff_on_grid_cell identifies the two criteria. Sine differences have frequencies of absolute value at most N, so all possible sign changes occur at grid points.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CommonAnchorPrescribedSignAngles.AngleCriterion`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CommonAnchorPrescribedSignAngles.IsEdgeSign`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CommonAnchorPrescribedSignAngles.SignedSupport`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CommonAnchorPrescribedSignAngles.cycleSign`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CommonAnchorPrescribedSignAngles.signed_spectral_angle`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CommonAnchorPrescribedSignAngles.signed_spectral_angle_iff_on_grid_cell`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CommonAnchorPrescribedSignAngles.signed_spectrum_iff_cycle_products`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/CommonAnchorPositiveMagnitudes](CommonAnchorPositiveMagnitudes.md)
- Dependency: [D5/S3/Combinatorics/SpectralGraph/CommonAnchorSpectralAngles](CommonAnchorSpectralAngles.md)
