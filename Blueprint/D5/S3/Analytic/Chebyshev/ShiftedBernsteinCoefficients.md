# Bernstein coefficients of the shifted Chebyshev polynomial

## Abstract

The Bernstein coefficients of the shifted Chebyshev polynomial are signed quotients of binomial coefficients, largest in modulus at the middle index.

**Theorem 1.1 (The expansion over the integers).**

$$\forall n \in \mathbb{N},\; \operatorname{comp}\left(T\left(n\right), 2 X-1\right) = \sum_{0\le k\le n} (-1)^{n-k} \operatorname{choose}\left(2 n, 2 k\right) X^{k} (1-X)^{n-k}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Chebyshev/ShiftedBernsteinCoefficients.chebyshev_comp_two_mul_X_sub_one` (`✓ std3`). ∎

*Citation.* Mohammad A. AlQudah and Maalee N. AlMheidat (2016). *Change of basis for generalized Chebyshev Koornwinder's type polynomials of first kind*. DOI: [10.48550/arXiv.1503.07393](https://doi.org/10.48550/arXiv.1503.07393). URL: <https://arxiv.org/abs/1503.07393v3>.

*Commentary.*

Here T(n) is the Chebyshev polynomial of the first kind of index n, comp(P, Q) is the polynomial P(Q(X)), choose is the binomial coefficient, and the equality holds in the ring of integer polynomials. Applying the ring map from the integers gives the same identity over every commutative ring.

It suffices to compare the values at every complex number p. Choose complex a and b with a² = p and b² = p - 1, and put u = (a + b)² and v = (a - b)². Then u v = (a² - b²)² = 1 and u + v = 2(2p - 1). By a known identity for power sums of two inverse numbers, uⁿ + vⁿ = 2 T(n)((u + v)/2), which is 2 T(n)(2p - 1). On the other hand, uⁿ + vⁿ = (a + b)²ⁿ + (a - b)²ⁿ. In the two binomial expansions the terms with an odd power of b cancel and the others are doubled. Since b² = -(1 - p), the term with index 2k contributes the sign (-1)ⁿ⁻ᵏ. AlQudah and AlMheidat print the same signs and ratios of coefficients, with the argument written x on the interval from 0 to 1 and with a repeated scalar factor. The Library note gives the details.

**Theorem 1.2 (The Bernstein coefficients).**

$$\forall n \in \mathbb{N},\; \forall a \in \operatorname{Fin}\left(n+1\right) \to \mathbb{R},\; (\operatorname{comp}\left(T\left(n\right), 2 X-1\right) = \sum_{0\le k\le n} a\left(k\right) \operatorname{bernstein}\left(n, k\right)) \Leftrightarrow (\forall k \in \operatorname{Fin}\left(n+1\right),\; a\left(k\right) = (-1)^{n-k} \frac{\operatorname{choose}\left(2 n, 2 k\right)}{\operatorname{choose}\left(n, k\right)})$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Chebyshev/ShiftedBernsteinCoefficients.chebyshev_eq_sum_bernstein_iff` (`✓ std3`). ∎

*Citation.* Mohammad A. AlQudah and Maalee N. AlMheidat (2016). *Change of basis for generalized Chebyshev Koornwinder's type polynomials of first kind*. DOI: [10.48550/arXiv.1503.07393](https://doi.org/10.48550/arXiv.1503.07393). URL: <https://arxiv.org/abs/1503.07393v3>.

*Commentary.*

The polynomial bernstein(n, k) is choose(n, k) Xᵏ (1 - X)ⁿ⁻ᵏ with real coefficients. The theorem says that the displayed numbers are coefficients of T(n)(2X - 1) in this basis, and that no other numbers are.

Divide the coefficient of Xᵏ (1 - X)ⁿ⁻ᵏ in the integer expansion by the nonzero number choose(n, k). Uniqueness is the linear independence of the Bernstein polynomials of a fixed degree.

**Theorem 1.3 (Ratios and the largest modulus).**

$$\forall n \in \mathbb{N},\; (\forall k \in \mathbb{N},\; (k < n) \Rightarrow (\frac{\frac{\operatorname{choose}\left(2 n, 2 (k+1)\right)}{\operatorname{choose}\left(n, (k+1)\right)}}{\frac{\operatorname{choose}\left(2 n, 2 k\right)}{\operatorname{choose}\left(n, k\right)}} = \frac{2 n-2 k-1}{2 k+1})) \land (\forall k \in \mathbb{N},\; (k \le n) \Rightarrow ((\frac{\operatorname{choose}\left(2 n, 2 k\right)}{\operatorname{choose}\left(n, k\right)} \le \frac{\operatorname{choose}\left(2 n, 2 \lfloor n/2\rfloor\right)}{\operatorname{choose}\left(n, \lfloor n/2\rfloor\right)}) \land ((\frac{\operatorname{choose}\left(2 n, 2 k\right)}{\operatorname{choose}\left(n, k\right)} = \frac{\operatorname{choose}\left(2 n, 2 \lfloor n/2\rfloor\right)}{\operatorname{choose}\left(n, \lfloor n/2\rfloor\right)}) \Leftrightarrow ((k = \lfloor n/2\rfloor) \lor (k = \lfloor (n+1)/2\rfloor)))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Chebyshev/ShiftedBernsteinCoefficients.bernstein_modulus_ratio_and_max` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mohammad A. AlQudah and Maalee N. AlMheidat (2016). *Change of basis for generalized Chebyshev Koornwinder's type polynomials of first kind*. DOI: [10.48550/arXiv.1503.07393](https://doi.org/10.48550/arXiv.1503.07393). URL: <https://arxiv.org/abs/1503.07393v3>.

*Commentary.*

The quotients are rational numbers, and the floors are integer parts of n/2 and (n + 1)/2. The two indices agree when n is even and are the two middle indices when n is odd. The indices k run through the natural numbers.

Multiplying the usual relations between neighbouring binomial coefficients gives the ratio (2n - 2k - 1)/(2k + 1). It exceeds 1 as long as 2k + 2 ≤ n, so the moduli increase strictly up to the index ⌊n/2⌋. The modulus at k equals the modulus at n - k, which settles the indices above ⌊n/2⌋: n - k = ⌊n/2⌋ means k = ⌊(n + 1)/2⌋. The ratio is also recorded as Eq. (1.6) of AlQudah and AlMheidat. The position of the maximum is an elementary consequence, and no novelty is claimed.

**Theorem 1.4 (Means of functions of independent bits).**

$$\forall N \in \mathbb{N},\; \forall \alpha,\beta\in \mathbb{R}, \forall P \in \mathbb{R}[X],\; \forall S \in \operatorname{Set}\left(\mathbb{R}\right),\; (\operatorname{Infinite}\left(S\right)) \Rightarrow ((\exists s \in (\operatorname{Fin}\left(N\right) \to \operatorname{Bool}) \to \mathbb{R},\; (\forall w \in \operatorname{Fin}\left(N\right) \to \operatorname{Bool},\; s\left(w\right) \in [\alpha, \beta]) \land (\forall p \in S,\; P\left(p\right) = \sum_{w:\operatorname{Fin}\left(N\right) \to \operatorname{Bool}} s\left(w\right) \prod_{i:\operatorname{Fin}\left(N\right)} \operatorname{weight}\left(p, w\left(i\right)\right))) \Leftrightarrow (\exists a \in \operatorname{Fin}\left(N+1\right) \to \mathbb{R},\; (\forall k \in \operatorname{Fin}\left(N+1\right),\; a\left(k\right) \in [\alpha, \beta]) \land (P = \sum_{0\le k\le N} a\left(k\right) \operatorname{bernstein}\left(N, k\right))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Chebyshev/ShiftedBernsteinCoefficients.exists_mean_of_bits_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vineet Goyal and Karl Sigman (2012). *On simulating a class of Bernstein polynomials*. DOI: [10.1145/2133390.2133396](https://doi.org/10.1145/2133390.2133396). URL: <https://doi.org/10.1145/2133390.2133396>.

*Commentary.*

The set S is any infinite set of real numbers, and P(p) is the value of P at p. The function s assigns a real number to each word of N bits. The bits are independent and each is true with probability p, so weight(p, b) is p for b = true and 1 - p for b = false, and the sum over the words is the mean of s. The interval from 0 to 1 is one choice of S. For p outside it the sum is still defined by the same expression but is no longer a mean. The coefficients a(k) are unique, so the right-hand side says that P has degree at most N and that all its Bernstein coefficients of degree N lie in the interval.

The probability of a word with k true bits is pᵏ (1 - p)ᴺ⁻ᵏ. There are choose(N, k) such words. Hence the mean of s is the combination of the Bernstein polynomials whose coefficient at k is the average of s over the words with k true bits, and an average of numbers in the interval lies in the interval. Agreement at infinitely many points gives equality of polynomials. Conversely, let s take the value a(k) on every word with k true bits. Infinity of S is needed: on a finite set, adding to P a multiple of the product of the factors X - x over the points x of the set changes no value there. The abstract of Goyal and Sigman states that a Bernoulli variable of bias f(p) can be simulated from a number of samples computable in advance if and only if f is a Bernstein polynomial with coefficients between 0 and 1. Their full text was not consulted; the equivalence for N bits and an arbitrary interval is derived here, and no novelty is claimed.

Together these statements determine by hand how strongly a mean of N = n bits can follow T(n)(2p - 1). For a real number c, some function of n bits with values between -1 and 1 has mean c T(n)(2p - 1) for all p exactly when |c| times the largest modulus is at most 1. This combination is not a separate Lean theorem.

## References

- Truth anchor: `D5/S3/Analytic/Chebyshev/ShiftedBernsteinCoefficients.bernstein_modulus_ratio_and_max`
- Truth anchor: `D5/S3/Analytic/Chebyshev/ShiftedBernsteinCoefficients.chebyshev_comp_two_mul_X_sub_one`
- Truth anchor: `D5/S3/Analytic/Chebyshev/ShiftedBernsteinCoefficients.chebyshev_eq_sum_bernstein_iff`
- Truth anchor: `D5/S3/Analytic/Chebyshev/ShiftedBernsteinCoefficients.exists_mean_of_bits_iff`
- Dependency: [D5/S3/Analytic/SeriesInequalities/OccilBernsteinCorrectionRefutation](../SeriesInequalities/OccilBernsteinCorrectionRefutation.md)
