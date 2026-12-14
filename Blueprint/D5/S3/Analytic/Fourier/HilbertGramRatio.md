# Normalized Hilbert Gram determinants

## Abstract

Relative determinants of unit-interval monomial Gram matrices.

**Theorem 1.1 (Exact positive normalization).**

$$\operatorname{R}\left(b\right)=\prod_{0\le i<j<n} \frac{\operatorname{b}\left(j\right)-\operatorname{b}\left(i\right)}{j-i} \prod_{0\le i,j<n} \frac{i+j+1}{\operatorname{b}\left(i\right)+j+1}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/HilbertGramRatio.normalized_gram_ratio` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each n ≥ 0 let c be the consecutive exponent list c(i) = i for zero-based indices. The mixed Gram matrix H(b,c) has entry 1/(b(i)+c(j)+1), the integral of the corresponding product of monomials over the unit interval. In the displayed equality, R(b) is det H(b,c) divided by det H(c,c). For every strictly increasing list b of n nonnegative integer exponents, R(b) is strictly positive and satisfies the displayed identity. For the degree-zero list b = c, R(b) = 1, including the empty list.

Apply the additive Cauchy determinant formula to both determinants. The fixed column Vandermonde cancels. Divide the remaining row gaps and pairing denominators factor by factor. All gaps in the numerator and denominator are positive on increasing index pairs, and the pairing denominators are positive for all pairs.

For the determinant calculation in equation (6), read the partition from its smallest part to its largest. The shape (2) increases only the last exponent by two. The shape (1,1) increases the last two exponents by one and requires n ≥ 2. Row factors at unchanged exponents and gap factors between two unchanged exponents are one. For (2), only the gaps ending at the last index and the last row's denominators contribute. For (1,1), the gap between the two shifted indices stays one. The two gap ratios at each earlier index telescope, as do the two shifted row factors in each column. These give determinant products for both second-degree shapes. https://github.com/the-omega-institute/trureturing-books/issues/10404#issuecomment-7687311586

## References

- Truth anchor: `D5/S3/Analytic/Fourier/HilbertGramRatio.normalized_gram_ratio`
- Dependency: [D5/S3/Arith/Lattices/HilbertSmith/CauchyDeterminant](../../Arith/Lattices/HilbertSmith/CauchyDeterminant.md)
