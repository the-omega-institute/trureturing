# Veronese determining matrices

## Abstract

Exact support and positive powers of Veronese determining matrices.

For natural b and m, let c(b,m,e) be the coefficient of X to the power e in the mth power of the sum of the first b monomials. It is zero at negative integer indices. For natural r, let U be the real matrix on the finite index set of size m minus r minus one, using truncated subtraction. Its entry at zero-based i,j is c(b,m,b(r+i+1)−(r+j+1)). Let C be U at r=0.

**Theorem 1.1 (Exact support of the digit coefficients).**

$$0<\operatorname{c}\left(b, m, e\right)\iff0\leq e\land e\leq m(b-1)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Veronese/CoefficientMatrix.digitCoefficient_pos_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For b ≥ 1 the upper bound is the degree bound. For a nonnegative e within the degree bound, remove a digit equal to the smaller of e and b−1 and continue with the remaining m−1 digits.

**Theorem 1.2 (The determining matrix is a principal tail).**

$$U=C_{I,I}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Veronese/CoefficientMatrix.determiningMatrix_eq_submatrix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural b,m,r, the ordered list I in the full matrix is obtained by adding r to each zero-based index of U. Restricting both indices of C along that list gives the signed exponent defining U.

**Theorem 1.3 (The three central diagonals are positive).**

$$b\geq2\land i\leq j+1\land j\leq i+1\implies U_{i,j}>0$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Veronese/CoefficientMatrix.determiningMatrix_band_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For indices i and j of U, the two one-step inequalities put the signed digit index between zero and m(b−1). This includes the smallest base b=2.

**Theorem 1.4 (Positive entries in powers of the determining matrix).**

$$b\geq2\land n\geq m-r-2\implies(U^{n})_{i,j}>0$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Veronese/CoefficientMatrix.determiningMatrix_pow_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here m−r−2 uses truncated subtraction. A product term can move one position at a time from i to j and use diagonal factors for any extra steps. Every factor on this path is positive, and the other terms are nonnegative. The conclusion holds for all indices i and j of U.

## References

- Truth anchor: `D5/S3/Combinatorics/Veronese/CoefficientMatrix.determiningMatrix_band_pos`
- Truth anchor: `D5/S3/Combinatorics/Veronese/CoefficientMatrix.determiningMatrix_eq_submatrix`
- Truth anchor: `D5/S3/Combinatorics/Veronese/CoefficientMatrix.determiningMatrix_pow_pos`
- Truth anchor: `D5/S3/Combinatorics/Veronese/CoefficientMatrix.digitCoefficient_pos_iff`
