# Rank and trace bounds for real skew matrices

## Abstract

Rank parity and the spectral theorem give bounds for real skew contractions.

**Theorem 1.1 (Singularity in odd dimension).**

$$\operatorname{det}\left(K\right) = 0$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/RealSkewSpectralBounds.det_skew_odd` (`✓ std3`). ∎

*Citation.* F. R. Gantmacher (1959). *The Theory of Matrices, Volume II*. URL: <https://webhomes.maths.ed.ac.uk/~v1ranick/papers/gantmacher1.pdf#page=205>.

*Commentary.*

A real skew-symmetric square matrix K of odd order is singular. Gantmacher records the classical even-rank theorem in The Theory of Matrices, volume II, chapter XI, section 4, Theorem 6. Here alternation descends to the radical quotient, and a symplectic basis makes its dimension even. That quotient dimension equals the matrix rank.

**Theorem 1.2 (Trace is at most rank below the identity).**

$$\operatorname{tr}\left(A\right) \leq \operatorname{rank}\left(A\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/RealSkewSpectralBounds.trace_le_rank_of_complement_posSemidef` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let A be a finite real square matrix. If I minus A is positive semidefinite, then A is symmetric, and its eigenvalues are at most one by the spectral theorem. Every zero eigenvalue contributes zero to the trace, and each nonzero eigenvalue contributes at most one.

**Theorem 1.3 (Loss of squared Frobenius norm).**

$$n - \operatorname{tr}\left(K^{T}K\right) \geq d$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/RealSkewSpectralBounds.skew_trace_defect_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a real skew-symmetric n-by-n contraction K, the displayed inequality holds with d equal to one when n is odd, and with d equal to two when n is even and K is singular. The contraction hypothesis means I minus K transpose times K is positive semidefinite. The spectral trace bound gives a loss at least the nullity of K. Rank parity supplies the two nullity bounds. The three-by-n flat-product purity proof uses these inequalities in request #1831.

**Theorem 1.4 (Rank of the even singular skew defect).**

$$2 \leq \operatorname{rank}\left(I - K^{T}K\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/RealSkewSpectralBounds.even_singular_skew_defect_rank_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a real singular skew-symmetric matrix K of even order, the kernel of K has dimension at least two. The defect fixes every vector of that kernel, so the kernel lies in its image.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/RealSkewSpectralBounds.det_skew_odd`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/RealSkewSpectralBounds.even_singular_skew_defect_rank_lower`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/RealSkewSpectralBounds.skew_trace_defect_lower`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/RealSkewSpectralBounds.trace_le_rank_of_complement_posSemidef`
- Dependency: [D5/S3/QuadraticForms/RadicalQuotientIsometry](../../QuadraticForms/RadicalQuotientIsometry.md)
- Dependency: [D5/S3/QuadraticForms/SymplecticBasis](../../QuadraticForms/SymplecticBasis.md)
