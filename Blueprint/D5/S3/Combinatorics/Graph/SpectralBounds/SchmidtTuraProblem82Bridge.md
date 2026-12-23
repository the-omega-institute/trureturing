# Signature boxes and distance inertia

## Abstract

Signature boxes give upper bounds on the strictly positive distance spectrum.

**Definition 1.1 (Dual matrix at zero).**

Lean statement: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82Bridge.signatureDual`

*Formalization.* `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82Bridge.signatureDual` (`✓ std3`).

*Citation.* Dionatan R. Schmidt and Fernando C. Tura (2026). *The inertia of the distance matrix of threshold graphs*. DOI: [10.48550/arXiv.2612.02794](https://doi.org/10.48550/arXiv.2612.02794). URL: <https://arxiv.org/abs/2612.02794v1>.

*Commentary.*

Subtract two from each original endpoint size. The only nonzero off-diagonal entries are the couplings √2 between consecutive original cells.

**Theorem 1.2 (Padding the principal matrix).**

Lean statement: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82Bridge.sigPos_masked_eq_principal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82Bridge.sigPos_masked_eq_principal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dionatan R. Schmidt and Fernando C. Tura (2026). *The inertia of the distance matrix of threshold graphs*. DOI: [10.48550/arXiv.2612.02794](https://doi.org/10.48550/arXiv.2612.02794). URL: <https://arxiv.org/abs/2612.02794v1>.

*Commentary.*

Keep the bounded coordinates at their finite box tops in the original order and put zero rows and columns at all unbounded coordinates. Restriction and extension by zero give the same strictly positive index for the padded and principal forms, including when the principal form is singular.

**Theorem 1.3 (A uniform criterion).**

Lean statement: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82Bridge.graph_positiveCount_ge_two_iff_of_signature_certificates`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82Bridge.graph_positiveCount_ge_two_iff_of_signature_certificates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dionatan R. Schmidt and Fernando C. Tura (2026). *The inertia of the distance matrix of threshold graphs*. DOI: [10.48550/arXiv.2612.02794](https://doi.org/10.48550/arXiv.2612.02794). URL: <https://arxiv.org/abs/2612.02794v1>.

*Commentary.*

For a graph with k levels and the surjective alternating cell representation, the existing graph-to-dual theorem gives the dual positive index as the distance positive count plus k − 1. Each generator must have dual positive index at least k + 1. Each box must have finite principal positive index plus the number of unbounded coordinates at most k. Every positive signature above none of the generators must lie in at least one such box.

Increasing coordinates adds a nonnegative diagonal form. Inside a box, intersect a positive subspace with the vectors vanishing at the unbounded coordinates. Its dimension decreases by at most the number of those coordinates. The remaining form is bounded above by the finite principal form at the box top. These two bounds give at least two strictly positive distance eigenvalues exactly when the signature dominates a generator.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82Bridge.graph_positiveCount_ge_two_iff_of_signature_certificates`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82Bridge.sigPos_masked_eq_principal`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82Bridge.signatureDual`
- Dependency: [D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem84](SchmidtTuraProblem84.md)
