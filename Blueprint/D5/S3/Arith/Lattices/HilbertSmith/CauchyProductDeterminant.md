# The signed product Cauchy determinant

## Abstract

The finite product Cauchy determinant has a signed power and a continuous normalized factor.

**Theorem 1.1 (Signed factorization and normalization).**

Lean statement: `D5/S3/Arith/Lattices/HilbertSmith/CauchyProductDeterminant.signed_minor_factorization`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/HilbertSmith/CauchyProductDeterminant.signed_minor_factorization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let p and y be real arrays of length k, with every y(i) nonzero. Write V(x) for the product of x(j) − x(i) over i < j. The normalized factor g(t) is the product of 1/(1 + t p(j) y(i)) over all row and column pairs. It is continuous at zero and g(0) = 1.

Whenever every denominator is nonzero, the matrix with row i, column j entry 1/(1 + t p(j) y(i)) has determinant (−t) raised to k(k−1)/2, times V(p)V(y)g(t). If both arrays are strictly increasing and all denominators are positive, the coefficient V(p)V(y)g(t) is strictly positive. Its value at zero is V(p)V(y). For k = 0 the determinant and all products are 1.

Use the additive Cauchy formula with row coordinates −1/y(i) and column coordinates −t p(j). The additive matrix is the product Cauchy matrix with row i scaled by −y(i). The projective Vandermonde formula accounts for the row denominators. Each ordered column pair contributes one factor −t, with k(k−1)/2 pairs. Canceling the row scales gives the signed formula.

In equation (3) of the bank-jump calculation, the source row coordinate p_i in (1, 2) is Lean's y(i), and the source column coordinate y_j in (a, b), with 0 < a < b, is Lean's p(j). https://github.com/the-omega-institute/trureturing-books/issues/10394#issuecomment-7684976110

Additive Cauchy determinant. https://github.com/the-omega-institute/trureturing/blob/ad68f17dff9d0958a157d8488d4235ccbf98eaae/D5/S3/Arith/Lattices/HilbertSmith/CauchyDeterminant.lean#L85

## References

- Truth anchor: `D5/S3/Arith/Lattices/HilbertSmith/CauchyProductDeterminant.signed_minor_factorization`
- Dependency: [D5/S3/Arith/Lattices/HilbertSmith/CauchyDeterminant](CauchyDeterminant.md)
