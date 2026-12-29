# Enclosures of the eigenvalues of small rational matrices

## Abstract

Halving encloses the two eigenvalues of a rational matrix of size two with nonnegative discriminant, and the three eigenvalues of a matrix of size three with supplied isolating intervals, and the sums and products overlap the trace and the determinant.

A matrix A of size two has the rational entries a(A), b(A) in the first and c(A), d(A) in the second row, the trace tr(A), the determinant det(A), the characteristic polynomial char(A) and its discriminant disc(A). changes(p, I) says that the polynomial p changes sign across the interval I.

low(A, k) and high(A, k) are the intervals of level k that halving gives for the two eigenvalues. pair(t, d, S, U) says that S and U are ordered intervals at or below and at or above t/2, and that x^2 - t x + d falls through zero across S and rises through zero across U. For a symmetric matrix symLow(A, k) and symHigh(A, k) are the halvings of [min(a, d) - |b|, min(a, d)] and [max(a, d), max(a, d) + |b|] for the entries a, b and d of A. later(s, I) reads I from level s on, and dyadic(I) says that the intervals I(k) are ordered, nested and at most 2^-k wide.

For a matrix of size three the isolating intervals are supplied. No real number is constructed. The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Rational eigenvalues and the discriminant).**

$${(\forall A, \left({(\forall x, {(\exists v, w, \operatorname{eigenvector}\left(A, x, v, w\right))} \Leftrightarrow \operatorname{val}\left(\operatorname{char}\left(A\right), x\right) = 0)} \land \left(0 \le \operatorname{disc}\left(A\right) \Leftrightarrow {(\exists I, \operatorname{changes}\left(\operatorname{char}\left(A\right), I\right))}\right)\right) \land \left(\operatorname{symmetric}\left(A\right) \Rightarrow 0 \le \operatorname{disc}\left(A\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/RationalEigenvalueEnclosures.eigenvalue_criteria` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

eigenvector(A, x, v, w) says that the rational vector (v, w) is not zero and that A sends it to x times itself.

These are Omega.RationalMat2.eigenvalue_iff, disc_nonneg_iff and disc_nonneg_of_symmetric.

**Theorem 1.2 (Two enclosures for matrices of size two).**

$${(\forall A, 0 \le \operatorname{disc}\left(A\right) \Rightarrow {(\forall k, m, \left(\left(\left(\left(\left(\operatorname{mem}\left(0, \operatorname{horner}\left(\operatorname{char}\left(A\right), \operatorname{low}\left(A, k\right)\right)\right) \land \operatorname{mem}\left(0, \operatorname{horner}\left(\operatorname{char}\left(A\right), \operatorname{high}\left(A, m\right)\right)\right)\right) \land \operatorname{overlap}\left(\operatorname{low}\left(A, k\right) + \operatorname{high}\left(A, m\right), \operatorname{tr}\left(A\right)\right)\right) \land \operatorname{overlap}\left(\operatorname{low}\left(A, k\right) \cdot \operatorname{high}\left(A, m\right), \operatorname{det}\left(A\right)\right)\right) \land \operatorname{pair}\left(\operatorname{tr}\left(A\right), \operatorname{det}\left(A\right), \operatorname{low}\left(A, k\right), \operatorname{high}\left(A, m\right)\right)\right) \land \operatorname{width}\left(\operatorname{low}\left(A, k\right)\right) = \frac{1 + \operatorname{disc}\left(A\right)}{2^{k + 1}}\right) \land \operatorname{width}\left(\operatorname{high}\left(A, m\right)\right) = \frac{1 + \operatorname{disc}\left(A\right)}{2^{m + 1}})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/RationalEigenvalueEnclosures.eigenvalue_enclosures` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For symmetric matrices the condition on the discriminant always holds.

These are Omega.RationalMat2.zero_mem_characteristic_roots, trace_det_overlap, Omega.RatioInterval.Quadratic.pair_roots and width_roots.

**Theorem 1.3 (Approximate eigenvectors with an error bound).**

$${(\forall A, {(\forall I, K, x, \left(\left(\left(\operatorname{ordered}\left(I\right) \land \operatorname{inside}\left(I, K\right)\right) \land \operatorname{changes}\left(\operatorname{char}\left(A\right), I\right)\right) \land \operatorname{mem}\left(x, I\right)\right) \Rightarrow \left(\left(\operatorname{b}\left(A\right) \ne 0 \Rightarrow \left(\operatorname{residual}\left(A, x, 1, \frac{x - \operatorname{a}\left(A\right)}{\operatorname{b}\left(A\right)}\right) = 0 \land \left|\operatorname{residual}\left(A, x, 2, \frac{x - \operatorname{a}\left(A\right)}{\operatorname{b}\left(A\right)}\right)\right| \le \frac{\operatorname{slope}\left(A, K\right) \cdot \operatorname{width}\left(I\right)}{\left|\operatorname{b}\left(A\right)\right|}\right)\right) \land \left(\operatorname{c}\left(A\right) \ne 0 \Rightarrow \left(\operatorname{residual}\left(\operatorname{swap}\left(A\right), x, 1, \frac{x - \operatorname{d}\left(A\right)}{\operatorname{c}\left(A\right)}\right) = 0 \land \left|\operatorname{residual}\left(\operatorname{swap}\left(A\right), x, 2, \frac{x - \operatorname{d}\left(A\right)}{\operatorname{c}\left(A\right)}\right)\right| \le \frac{\operatorname{slope}\left(\operatorname{swap}\left(A\right), K\right) \cdot \operatorname{width}\left(I\right)}{\left|\operatorname{c}\left(A\right)\right|}\right)\right)\right))} \land \left(\left(\operatorname{b}\left(A\right) = 0 \land \operatorname{c}\left(A\right) = 0\right) \Rightarrow \left(\operatorname{eigenvector}\left(A, \operatorname{a}\left(A\right), 1, 0\right) \land \operatorname{eigenvector}\left(A, \operatorname{d}\left(A\right), 0, 1\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/RationalEigenvalueEnclosures.approximate_eigenvectors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

residual(A, x, i, y) is the entry i of A - x applied to the vector (1, y). swap(A) exchanges the two coordinates, and slope(A, K) bounds the slope of the characteristic polynomial on K. K contains the interval I. The last clause covers a diagonal matrix.

These are Omega.RationalMat2.approximate_eigenvector_first, approximate_eigenvector_second and eigenvectors_of_diagonal.

**Theorem 1.4 (Symmetric matrices of size two).**

$${(\forall A, \operatorname{symmetric}\left(A\right) \Rightarrow \left(\left(\left({(\forall k, m, \left(\operatorname{pair}\left(\operatorname{tr}\left(A\right), \operatorname{det}\left(A\right), \operatorname{symLow}\left(A, k\right), \operatorname{symHigh}\left(A, m\right)\right) \land \operatorname{overlap}\left(\operatorname{symLow}\left(A, k\right) + \operatorname{symHigh}\left(A, m\right), \operatorname{tr}\left(A\right)\right)\right) \land \operatorname{overlap}\left(\operatorname{symLow}\left(A, k\right) \cdot \operatorname{symHigh}\left(A, m\right), \operatorname{det}\left(A\right)\right))} \land {(\forall k, \operatorname{width}\left(\operatorname{symLow}\left(A, k\right)\right) = \frac{\left|\operatorname{b}\left(A\right)\right|}{2^{k}} \land \operatorname{width}\left(\operatorname{symHigh}\left(A, k\right)\right) = \frac{\left|\operatorname{b}\left(A\right)\right|}{2^{k}})}\right) \land {(\forall s, \left|\operatorname{b}\left(A\right)\right| \le 2^{s} \Rightarrow \left(\operatorname{dyadic}\left(\operatorname{later}\left(s, \operatorname{symLow}\left(A\right)\right)\right) \land \operatorname{dyadic}\left(\operatorname{later}\left(s, \operatorname{symHigh}\left(A\right)\right)\right)\right))}\right) \land {(\forall k, m, \operatorname{overlap}\left(\operatorname{symLow}\left(A, k\right), \operatorname{low}\left(A, m\right)\right) \land \operatorname{overlap}\left(\operatorname{symHigh}\left(A, k\right), \operatorname{high}\left(A, m\right)\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/RationalEigenvalueEnclosures.symmetric_eigenvalue_enclosures` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

symmetric(A) says that b(A) and c(A) agree.

These are Omega.RationalMat2.symmetric_trace_det, width_eigenvalues, isDyadic_eigenvalues and symmetric_overlap_roots.

**Theorem 1.5 (The gap between the eigenvalues of a symmetric matrix).**

$${(\forall A, \operatorname{symmetric}\left(A\right) \Rightarrow \left({(\forall k, m, \left(1 \le k \land 1 \le m\right) \Rightarrow \operatorname{max}\left(\left|\operatorname{a}\left(A\right) - \operatorname{d}\left(A\right)\right|, \left|\operatorname{b}\left(A\right)\right|\right) \le \operatorname{lower}\left(\operatorname{symHigh}\left(A, m\right)\right) - \operatorname{upper}\left(\operatorname{symLow}\left(A, k\right)\right))} \land \left(\operatorname{disc}\left(A\right) \ne 0 \Leftrightarrow {(\forall k, m, \left(1 \le k \land 1 \le m\right) \Rightarrow \operatorname{upper}\left(\operatorname{symLow}\left(A, k\right)\right) < \operatorname{lower}\left(\operatorname{symHigh}\left(A, m\right)\right))}\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/RationalEigenvalueEnclosures.symmetric_eigenvalue_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

After the first halving the two enclosures keep at least this distance. For a multiple of the identity the discriminant is zero.

These are Omega.RationalMat2.symmetric_gap and symmetric_separated_iff.

**Theorem 1.6 (Matrices of size three with isolating intervals).**

$${(\forall A, I, J, K, \operatorname{isolates}\left(A, I, J, K\right) \Rightarrow \left({(\forall i, j, k, \left(\left(\operatorname{isolates}\left(A, \operatorname{up}\left(A, I, i\right), \operatorname{down}\left(A, J, j\right), \operatorname{up}\left(A, K, k\right)\right) \land \operatorname{overlap}\left(\operatorname{up}\left(A, I, i\right) + \operatorname{down}\left(A, J, j\right) + \operatorname{up}\left(A, K, k\right), \operatorname{tr}\left(A\right)\right)\right) \land \operatorname{overlap}\left(\operatorname{up}\left(A, I, i\right) \cdot \operatorname{down}\left(A, J, j\right) \cdot \operatorname{up}\left(A, K, k\right), \operatorname{det}\left(A\right)\right)\right) \land \operatorname{overlap}\left(\operatorname{up}\left(A, I, i\right) \cdot \operatorname{down}\left(A, J, j\right) + \operatorname{up}\left(A, I, i\right) \cdot \operatorname{up}\left(A, K, k\right) + \operatorname{down}\left(A, J, j\right) \cdot \operatorname{up}\left(A, K, k\right), \operatorname{minors}\left(A\right)\right))} \land {(\forall s, \left(\left(\operatorname{width}\left(I\right) \le 2^{s} \land \operatorname{width}\left(J\right) \le 2^{s}\right) \land \operatorname{width}\left(K\right) \le 2^{s}\right) \Rightarrow \left(\left(\operatorname{dyadic}\left(\operatorname{later}\left(s, \operatorname{up}\left(A, I\right)\right)\right) \land \operatorname{dyadic}\left(\operatorname{later}\left(s, \operatorname{down}\left(A, J\right)\right)\right)\right) \land \operatorname{dyadic}\left(\operatorname{later}\left(s, \operatorname{up}\left(A, K\right)\right)\right)\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/RationalEigenvalueEnclosures.three_isolated_eigenvalues` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

isolates(A, I, J, K) says that the characteristic polynomial changes its sign upwards on I, downwards on J and upwards on K, and that these intervals follow each other. up and down are the halvings, and minors(A) is the sum of the three principal minors of size two.

These are Omega.RationalMat3.trace_det_overlap, minors_overlap and isDyadic_eigenvalues.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/RationalEigenvalueEnclosures.approximate_eigenvectors`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/RationalEigenvalueEnclosures.eigenvalue_criteria`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/RationalEigenvalueEnclosures.eigenvalue_enclosures`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/RationalEigenvalueEnclosures.symmetric_eigenvalue_enclosures`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/RationalEigenvalueEnclosures.symmetric_eigenvalue_gap`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/RationalEigenvalueEnclosures.three_isolated_eigenvalues`
