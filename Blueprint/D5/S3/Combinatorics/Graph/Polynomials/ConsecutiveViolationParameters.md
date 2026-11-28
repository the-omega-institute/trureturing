# Parameters for arbitrary consecutive blocks

## Abstract

For every positive natural K, the arm parameter l=15·5^K and a least crossing index yield strict positivity of the determinant bracket on K consecutive indices.

Take j to be the least natural exponent with (5/3)^j≥2^l. Such an exponent exists because (5/3)^2>2. Comparing the powers at l gives l<j, and the minimality condition gives 3/5<2^l(3/5)^j≤1. For all h<K, the corresponding ratio t at j+h is strictly above (3/5)^K and at most one. Thus 5^K t>3^K≥1, while (j+h)/15>5^K. The bracket 4(j+h)t/15−(1+t)^2 is strictly positive because its first term exceeds four and its second term is at most four.

**Theorem 1.1 (Strictly positive bracket on every block length).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationParameters.exists_positive_block`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationParameters.exists_positive_block` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural K>0, there exists a natural j with 15·5^K<j≤2·15·5^K such that for every natural h<K, putting t=2^(15·5^K)(3/5)^(j+h) in the rationals gives (3/5)^K<t≤1 and 0<4(j+h)t/15−(1+t)^2.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationParameters.exists_positive_block`
