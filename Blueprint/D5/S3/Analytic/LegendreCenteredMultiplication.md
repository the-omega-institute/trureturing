# Centered Legendre Multiplication

## Abstract

Centered multiplication of normalized Legendre modes has one boundary column in the occupied determinant.

**Theorem 1.1 (Normalized centered multiplication).**

Lean statement: `D5/S3/Analytic/LegendreCenteredMultiplication.centered_mul_mode`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/LegendreCenteredMultiplication.centered_mul_mode` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a real midpoint c and positive interval length h, the mode of degree j evaluates the pinned shifted polynomial at (v−c)/h + 1/2. The factor (−1)^j sets its leading sign, and the ratio of square roots of 2j+1 and h supplies its Lebesgue normalization. For every real v, multiplication by v−c gives the upper and lower adjacent modes with coefficients h r_(j+1) and h r_j respectively, where r_j is j divided by twice the square root of 4j²−1. At degree zero the lower coefficient is zero. Positive length permits the affine rescaling.

**Theorem 1.2 (Single boundary column of an occupied determinant).**

Lean statement: `D5/S3/Analytic/LegendreCenteredMultiplication.centered_sum_mul_det`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/LegendreCenteredMultiplication.centered_sum_mul_det` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any positive length h, real midpoint c, natural k, and tuple of k+1 real points, take rows indexed by the points and columns indexed by the modes of degrees zero through k. Multiplying this determinant by the sum of the centered coordinates gives h r_(k+1) times the determinant with its last column replaced in place by degree k+1. The permutation expansion sends the coordinate sum into one-column actions. The lower coefficient at degree zero vanishes and repeated columns cancel, leaving the last upward transition. The identity applies on the ordered chamber and on tuples with repeated points.

## References

- Truth anchor: `D5/S3/Analytic/LegendreCenteredMultiplication.centered_mul_mode`
- Truth anchor: `D5/S3/Analytic/LegendreCenteredMultiplication.centered_sum_mul_det`
- Dependency: [D5/S3/Analytic/PolynomialL2Derivative](PolynomialL2Derivative.md)
