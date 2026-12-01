# The uniform bound on box-polynomial root ordinates

## Abstract

One positive constant bounds the absolute imaginary part of every box-polynomial root by the degree times the square root of the width.

**Definition 1.1 (The box polynomial of a rectangle).**

Lean statement: `D5/S3/Zeros/BoxPolynomialRootBound.partitionPolynomial`

*Formalization.* `D5/S3/Zeros/BoxPolynomialRootBound.partitionPolynomial` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For natural m and n, the polynomial B(m,n) is the sum over all weakly decreasing lists of m natural numbers between zero and n, with each list included once. For a list with entries a, the summand is the product of the factors X+a. The empty list contributes one. The Lean encoding implements Definition 2.1 of Ehrenborg, Happ, Hedmark and Hettle, Box polynomials and the excedance matrix, arXiv:1708.09804v1, p. 2.

**Theorem 1.2 (A uniform constant for Conjecture 9.7).**

$$\exists C\in \mathbb{R}, (0<C \land (\forall m,n\in \mathbb{N}, \forall z\in \mathbb{C}, B_{m,n}(z)=0 \Rightarrow \left|\operatorname{Im} z\right|\leq Cm\sqrt{n}))$$

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/BoxPolynomialRootBound.conjecture_9_7` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The witness is 1/√24. The degree-zero polynomial is one, the degree-one root is −n/2, and at width zero the polynomial is X to the power m. The same bound holds throughout these boundary cases.

Splitting the partition sum at its last entry gives the box recurrence. The forward difference Δp(X)=p(X+1)−p(X) and multiplication by X obey the commutation rule that yields the same recurrence for the n-fold difference of X to the power m+n divided by n!. This is Theorem 2.6 of the source and gives an equivalent polynomial for every m and n.

Centering at −n/2 replaces the forward differences by differences at shifts +1/2 and −1/2. A strict comparison of the products of squared moduli forces each centered root onto the imaginary axis. The coefficient below the leading term vanishes, and the ratio of the second coefficient below the leading term to the leading coefficient is nm(m−1)/24 for m≥2. Viète's formula and the degree-two Newton identity give the sum of squared ordinates nm(m−1)/12, with roots counted by multiplicity. A nonreal root and its conjugate contribute twice its square, giving the individual squared bound nm(m−1)/24.

For positive width, after centering, making monic and rotating to real roots, the n-fold convolution of the width-one polynomial has differential symbol (2 sin(u/2)/u) to the power n. The general finite free convolution theorem of Marcus, Spielman and Srivastava, arXiv:1504.00350v1, Theorems 1.1 and 1.7, gives O(m+√(mn)) for this specialization, which implies the uniform order in Conjecture 9.7. The coefficient argument here gives the explicit squared bound.

## References

- Truth anchor: `D5/S3/Zeros/BoxPolynomialRootBound.conjecture_9_7`
- Truth anchor: `D5/S3/Zeros/BoxPolynomialRootBound.partitionPolynomial`
