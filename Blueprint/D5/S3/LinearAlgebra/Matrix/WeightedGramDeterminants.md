# Determinants of matrices of quotients over a commutative ring

## Abstract

Determinants of matrices of quotients 1/(x+y), and of weighted sums of products of quotients 1/(p-z), are products of weights and differences divided by all denominators, over every commutative ring.

Let R be a commutative ring. det(n, m) is the determinant of the n by n array m. diffs(n, f) is the product of f(k) - f(j) over j < k < n, and den(n, f) the product of the entries f(i, j) over i, j < n. A quotient 1/s stands for an element u with u s = 1, so R need not be a field.

sum(n, f) is the sum and prod(n, f) the product of f(j) over j < n. cauchy(x, y) has the entries 1/(x(i) + y(j)). gram(n, b, w, c) has the entries b(i, 0) w(0) c(k, 0) + ... with one summand for each of the n points. transpose(c) exchanges rows and columns. at(z) is the function 1/(p(j) - z) of the point j. border(z) has a first row of ones and the rows at(z(1)), ..., at(z(n)). For the last theorem the probes are z(1), ..., z(n). gaps(n, z) is the product of z(k) - z(j) over 1 <= j < k <= n, and grid(n, p, z) the product of p(j) - z(i) over 1 <= i <= n and 0 <= j <= n.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The determinant of the reciprocals of sums).**

$${(\forall n, x, y, \operatorname{det}\left(n, \operatorname{cauchy}\left(x, y\right)\right) \cdot \operatorname{den}\left(n, x + y\right) = \operatorname{diffs}\left(n, x\right) \cdot \operatorname{diffs}\left(n, y\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/WeightedGramDeterminants.quotient_matrix_determinant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The nodes may repeat. In that case both sides are zero.

This is Omega.Determinant.det_cauchy.

**Theorem 1.2 (The determinant of a weighted sum of products).**

$${(\forall n, b, w, c, \operatorname{det}\left(n, \operatorname{gram}\left(n, b, w, c\right)\right) = \operatorname{prod}\left(n, w\right) \cdot \operatorname{det}\left(n, b\right) \cdot \operatorname{det}\left(n, \operatorname{transpose}\left(c\right)\right) \land {(\forall m, n < m \Rightarrow \operatorname{det}\left(m, \operatorname{gram}\left(n, b, w, c\right)\right) = 0)})}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/WeightedGramDeterminants.weighted_gram_determinant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The second clause says that n points cannot give a determinant other than zero with more than n rows.

These are Omega.Determinant.det_weighted_gram and det_weighted_gram_of_few.

**Theorem 1.3 (Divided differences of the readings).**

$${(\forall n, p, w, y, z, \operatorname{sum}\left(n, \operatorname{at}\left(y\right) \cdot w \cdot \operatorname{at}\left(z\right)\right) \cdot \left(y - z\right) = \operatorname{sum}\left(n, \operatorname{at}\left(y\right) \cdot w\right) - \operatorname{sum}\left(n, \operatorname{at}\left(z\right) \cdot w\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/WeightedGramDeterminants.weighted_quotients_divided_difference` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The equation holds also for y = z, where it says nothing about the sum itself.

This is Omega.Determinant.divided_difference.

**Theorem 1.4 (One row of total weight saves one probe).**

$${(\forall n, p, w, y, z, \operatorname{det}\left(n + 1, \operatorname{gram}\left(n + 1, \operatorname{border}\left(y\right), w, \operatorname{border}\left(z\right)\right)\right) \cdot \operatorname{grid}\left(n, p, y\right) \cdot \operatorname{grid}\left(n, p, z\right) = \operatorname{prod}\left(n + 1, w\right) \cdot \operatorname{diffs}\left(n + 1, p\right)^{2} \cdot \operatorname{gaps}\left(n, y\right) \cdot \operatorname{gaps}\left(n, z\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/WeightedGramDeterminants.bordered_weighted_determinant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first row and column contain the total weight and the readings at the probes, so n probes on each side serve n + 1 points. For n = 0 both sides are the total weight.

This is Omega.Determinant.det_weighted_products.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/WeightedGramDeterminants.bordered_weighted_determinant`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/WeightedGramDeterminants.quotient_matrix_determinant`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/WeightedGramDeterminants.weighted_gram_determinant`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/WeightedGramDeterminants.weighted_quotients_divided_difference`
