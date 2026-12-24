# The logarithmic finite part of the symmetric Cauchy corner

## Abstract

Strict increase and a finite logarithmic part for the symmetric Cauchy corner.

**Theorem 1.1 (Integrated increment, strict growth, and convergence).**

$$F(0)=0,\quad0\le r\le R\implies \int_{r}^{R} h(x) dx\le F(R)-F(r),\quad0\le r<R\implies F(r)<F(R),\quad\exists d\in[0,\sqrt{2}], F(r)\to d (r\to\infty)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCornerFinitePart.cauchy_corner_finite_part` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On complex Lebesgue L² of the real line, Cᵣ has kernel 1/(1 − i(x + y)) on (0, r) × (0, r) and zero elsewhere. The centered norm F(r) subtracts ½ log(1 + 2r) from the full trace norm of Cᵣ. Its increment from r to R is at least the integral of h(x) = 1/√(1 + 4x²) − 1/(1 + 2x). The statement includes the zero corner and the finite limit in [0, √2].

The projections onto (0, r) and (r, R) give a lower bound on the full trace norm by the sum of the two compressed norms. For the second block, multiply by the phase of 1 − 2ix. The rotated Laplace factorization identifies the weighted operator as a product of two Hilbert–Schmidt factors. Real polarization of the squared column sums makes its real trace an integral of the mixed features. Scalar Fubini and the pointwise feature identity give the reciprocal diagonal modulus as the shell density. Trace duality then gives the shell norm bound.

Subtracting the integral of 1/(1 + 2x) gives the centered increment. The density difference is positive for x > 0, so strict growth also holds from r = 0. The symmetric square comparison bounds the increasing centered norm above by √2.

The source-equivalence registration observes the centered norm as a function of radius in the limit clause. Shifting this observed function by 3 moves its unique limit above √2 and violates the registered law.

Proof source https://github.com/the-omega-institute/trureturing-books/issues/10092#issuecomment-7647247132

**Theorem 1.2 (Improved upper endpoint of the centered limit).**

$$\exists d\in[0,\sqrt{2} \cdot (1-\frac{\operatorname{exp}\left(-2\right)}{2})], \operatorname{finitePart}\left(r\right)\to d (r\to\infty)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCornerFinitePart.cauchy_corner_finite_part_improved` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At regularizer a = 1 the absolute logarithmic error bound applies to F(r) for every r ≥ 0. As r tends to infinity, the existing finite-part convergence transfers this uniform upper bound to the same limit d. The finite-part convergence theorem supplies the lower endpoint 0.

The elementary upper-bound note is associated with https://github.com/the-omega-institute/trureturing-requests/issues/2022. See the finite-part proof in the book source at https://github.com/the-omega-institute/trureturing-books/issues/10092#issuecomment-7647247132

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCornerFinitePart.cauchy_corner_finite_part`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCornerFinitePart.cauchy_corner_finite_part_improved`
- Dependency: [D5/S3/Analytic/Fourier/CauchyCornerSquareComparison](CauchyCornerSquareComparison.md)
- Dependency: [D5/S3/Quantum/Analysis/TraceClass/FinitePinching](../../Quantum/Analysis/TraceClass/FinitePinching.md)
