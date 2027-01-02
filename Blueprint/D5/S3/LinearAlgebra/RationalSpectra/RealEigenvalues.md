# Real eigenvalues of rational matrices

## Abstract

Rational matrices of every size: coefficients of the characteristic polynomial, the theorem of Cayley and Hamilton, a computed list of intervals for all real eigenvalues, eigenvectors, trace and determinant.

A matrix m of size n has the entries m(i, j) for indices below n. char(n, m) is its characteristic polynomial, the determinant of X - m, as the list of its coefficients. coeff(p, k) is the coefficient of degree k.

A real number is a sequence of rational intervals x(k) that are ordered, nested and at most 2^-k wide. Two real numbers are equal when x(k) and y(k) meet at every level k, and x = y is used in this sense. A rational number stands for the constant sequence. The statement eigenvalue(n, m, x) says that the real number x is a root of the characteristic polynomial of the rational matrix m.

The module on eigenvalue enclosures treats matrices of size three with given isolating intervals.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The coefficients of the characteristic polynomial).**

$${(\forall R, m, \operatorname{commutativeRing}\left(R\right) \Rightarrow \left({(\forall n, \operatorname{coeff}\left(\operatorname{char}\left(n, m\right), n\right) = 1)} \land {(\forall l, k, \operatorname{coeff}\left(\operatorname{char}\left(l + k, m\right), k\right) = \left(-1\right)^{l} \cdot \operatorname{minors}\left(l + k, k, m\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalSpectra/RealEigenvalues.characteristic_coefficients` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The entries of m belong to R, which has any equivalence relation as its equality. minors(n, k, m) is the sum of the determinants of all matrices that remain when k indices are removed from a matrix of size n, each with its row and its column.

These are Omega.Determinant.coeff_charpoly_size and coeff_charpoly_eq_removedSum.

**Theorem 1.2 (The theorem of Cayley and Hamilton).**

$${(\forall R, n, m, i, j, \left(\left(\operatorname{commutativeRing}\left(R\right) \land i < n\right) \land j < n\right) \Rightarrow \operatorname{entry}\left(\operatorname{val}\left(\operatorname{char}\left(n, m\right), m\right), i, j\right) = 0)}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalSpectra/RealEigenvalues.cayley_hamilton` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

val(p, m) is the sum of coeff(p, k) m^k for k from 0 to n, where m^0 is the identity matrix of size n.

This is Omega.Determinant.cayley_hamilton.

**Theorem 1.3 (All real eigenvalues of a rational matrix).**

$${(\forall n, m, \left(\left(\operatorname{length}\left(\operatorname{list}\left(n, m\right)\right) \le n \land \operatorname{ascending}\left(\operatorname{list}\left(n, m\right)\right)\right) \land {(\forall I, \operatorname{in}\left(I, \operatorname{list}\left(n, m\right)\right) \Rightarrow \left(\left(\left(\left(\operatorname{lower}\left(I\right) < \operatorname{upper}\left(I\right) \land \operatorname{strictChange}\left(\operatorname{sep}\left(\operatorname{char}\left(n, m\right)\right), I\right)\right) \land \operatorname{eigenvalue}\left(n, m, \operatorname{found}\left(n, m, I\right)\right)\right) \land \operatorname{within}\left(\operatorname{found}\left(n, m, I\right), I\right)\right) \land {(\forall x, \left(\operatorname{eigenvalue}\left(n, m, x\right) \land \operatorname{meets}\left(x, I\right)\right) \Rightarrow x = \operatorname{found}\left(n, m, I\right))}\right))}\right) \land {(\forall x, \operatorname{eigenvalue}\left(n, m, x\right) \Rightarrow {(\exists I, \left(\operatorname{in}\left(I, \operatorname{list}\left(n, m\right)\right) \land x = \operatorname{found}\left(n, m, I\right)\right) \land {(\forall J, \left(\operatorname{in}\left(J, \operatorname{list}\left(n, m\right)\right) \land x = \operatorname{found}\left(n, m, J\right)\right) \Rightarrow J = I)})})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalSpectra/RealEigenvalues.all_real_eigenvalues_isolated` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

list(n, m) is a list of rational intervals computed from the entries, and found(n, m, I) is the real number found by bisection in I. The matrix need not be symmetric. ascending says that each interval lies strictly to the left of all later ones, strictChange that the separable part sep of the characteristic polynomial has nonzero values of opposite signs at the ends, and meets(x, I) that every interval of x meets I.

This is Omega.RationalMatrix.eigenvalueIntervals_spec.

**Theorem 1.4 (Eigenvalues and eigenvectors).**

$${(\forall n, m, x, \operatorname{real}\left(x\right) \Rightarrow \left(\left(\operatorname{eigenvalue}\left(n, m, x\right) \Leftrightarrow {(\exists w, \operatorname{eigenvector}\left(n, m, x, w\right))}\right) \land {(\forall y, x = y \Rightarrow \left(\operatorname{eigenvalue}\left(n, m, x\right) \Leftrightarrow {(\exists w, \operatorname{rationalEigenvector}\left(n, m, y, w\right))}\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalSpectra/RealEigenvalues.eigenvalue_iff_eigenvector` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

real(x) says that x is a real number. eigenvector(n, m, x, w) says that the vector w is different from zero and m w = x w, where the entries of w are values at x of polynomials with rational coefficients. y is a rational number, and the entries of a rational eigenvector are rational.

These are Omega.RationalMatrix.isEigenvalue_iff_eigenvector and isEigenvalue_iff_of_overlap.

**Theorem 1.5 (Eigenvalues by approximate eigenvectors).**

$${(\forall n, m, x, \operatorname{real}\left(x\right) \Rightarrow \left(\operatorname{eigenvalue}\left(n, m, x\right) \Leftrightarrow {(\forall e, k, 0 < e \Rightarrow {(\exists y, w, \left(\operatorname{mem}\left(y, \operatorname{x}\left(k\right)\right) \land {(\exists j, j < n \land 1 \le \operatorname{abs}\left(\operatorname{w}\left(j\right)\right))}\right) \land {(\forall i, i < n \Rightarrow \operatorname{abs}\left(\operatorname{entry}\left(m \cdot w - y \cdot w, i\right)\right) \le e)})})}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalSpectra/RealEigenvalues.eigenvalue_iff_approximate_eigenvectors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The number y and the entries of w are rational.

This is Omega.RationalMatrix.isEigenvalue_iff_approximate.

**Theorem 1.6 (Trace and determinant).**

$${(\forall n, m, \operatorname{total}\left(\operatorname{char}\left(n, m\right)\right) = n \Rightarrow \left(\left(1 \le n \Rightarrow \operatorname{sumOfRoots}\left(\operatorname{char}\left(n, m\right)\right) = \operatorname{trace}\left(n, m\right)\right) \land \operatorname{productOfRoots}\left(\operatorname{char}\left(n, m\right)\right) = \operatorname{det}\left(n, m\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalSpectra/RealEigenvalues.trace_and_determinant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

total(p) is the sum of the multiplicities of the computed real roots of p. Each root enters the sum and the product as often as its multiplicity. The hypothesis says that all eigenvalues are real.

These are Omega.RationalMatrix.weightedSum_eigenvalues and memberProduct_eigenvalues.

**Theorem 1.7 (Three isolating intervals are found whenever they exist).**

$${(\forall t, e, d, \operatorname{length}\left(\operatorname{list}\left(\operatorname{cubic}\left(t, e, d\right)\right)\right) = 3 \Leftrightarrow {(\exists I, J, K, \operatorname{triple}\left(t, e, d, I, J, K\right))})} \land {(\forall A, I, J, K, \operatorname{list}\left(\operatorname{char}\left(3, A\right)\right) = \operatorname{three}\left(I, J, K\right) \Rightarrow \operatorname{isolates}\left(A, I, J, K\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalSpectra/RealEigenvalues.three_isolating_intervals_found` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

cubic(t, e, d) is x^3 - t x^2 + e x - d, and triple says that the three intervals follow each other strictly and that the cubic rises, falls and rises through zero across them. isolates(A, I, J, K) says this for the characteristic polynomial of a rational matrix A of size three.

These are Omega.RatioPolynomial.length_realRoots_eq_three_iff and Omega.RationalMat3.isolates_of_realRoots.

## References

- Truth anchor: `D5/S3/LinearAlgebra/RationalSpectra/RealEigenvalues.all_real_eigenvalues_isolated`
- Truth anchor: `D5/S3/LinearAlgebra/RationalSpectra/RealEigenvalues.cayley_hamilton`
- Truth anchor: `D5/S3/LinearAlgebra/RationalSpectra/RealEigenvalues.characteristic_coefficients`
- Truth anchor: `D5/S3/LinearAlgebra/RationalSpectra/RealEigenvalues.eigenvalue_iff_approximate_eigenvectors`
- Truth anchor: `D5/S3/LinearAlgebra/RationalSpectra/RealEigenvalues.eigenvalue_iff_eigenvector`
- Truth anchor: `D5/S3/LinearAlgebra/RationalSpectra/RealEigenvalues.three_isolating_intervals_found`
- Truth anchor: `D5/S3/LinearAlgebra/RationalSpectra/RealEigenvalues.trace_and_determinant`
