# Analytic corrected products of the golden germ

## Abstract

The infinite golden tail and the finite Euler corrections admit uniform prime bounds.

**Theorem 1.1 (Truncation at an arbitrary golden mode).**

$$\begin{aligned}\forall M\in \mathbb{N}, \forall p\in \operatorname{Primes}, \\(\forall s\in \mathbb{C}, 0<\operatorname{Re}(s) \implies \operatorname{L}(p,s)=1+\operatorname{S}(M,p,s)+\operatorname{R}(M,p,s)) \land\\\operatorname{Analytic}(\operatorname{R}(M,p),\operatorname{H}(0)) \land\\\forall e\in \mathbb{R}, 0<e \implies \forall s\in \mathbb{C}, e\leq \operatorname{Re}(s) \implies\\\operatorname{norm}(\operatorname{R}(M,p,s))\leq \frac{p^{-e\operatorname{beta}(M+1)}}{(1-\operatorname{q}(e))} \land\\(2\leq e\operatorname{beta}(M+1) \implies \operatorname{norm}(\operatorname{R}(M,p,s))\leq \frac{1}{(1-\operatorname{q}(e))p^{2}})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/EulerGerm/GoldenCorrectedProduct.golden_tail_uniform` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let phi be the golden ratio and beta(v) = floor((v+1)phi) - 1 - v(1-phi). For a natural prime p, L(p,s) sums p^(-s beta(v)) over v >= 0. R(M,p,s) sums precisely the terms v = k + M + 1 for k >= 0. Write S(M,p,s) for the finite sum of z(j) = exp(-beta(j+1)s log p) over 0 <= j < M. The initial term of L is one because beta(0) = 0.

Put q(e) = 2^(-e phi). The first omitted exponent is beta(M+1). H(e) is the open half-plane Re(s) > e. Analytic means complex analytic at every point of the indicated set. The estimate includes Re(s) = e.

Each consecutive difference of beta is either phi or phi squared. Summing k such gaps gives beta(k+M+1) >= beta(M+1) + k phi. For Re(s) >= e > 0 the kth tail term therefore has modulus at most p^(-e beta(M+1)) q(e)^k. Summation gives the first inequality. When e beta(M+1) >= 2 the leading power is at most 1/p^2. Absolute convergence justifies the split, so the tail on H(0) equals the analytic local factor minus an entire finite sum and the constant one. At s = 0 every summand is one and the series diverges.

**Theorem 1.2 (Signed corrections and their analytic prime product).**

$$\begin{aligned}\forall M\in \mathbb{N}, \forall N\in \mathbb{N}, \exists c:\operatorname{E}(M,N)\to \mathbb{Z}, \forall e\in \mathbb{R}, \\2\leq e\operatorname{beta}(M+1) \implies 2\leq (N+1)e\varphi^{2} \implies\\\exists C\in \mathbb{R},\\(\forall p\in \operatorname{Primes}, \operatorname{Analytic}(\operatorname{K}(M,N,c,p),\operatorname{H}(e)) \land\\(\forall s\in \operatorname{H}(e), \operatorname{norm}(\operatorname{K}(M,N,c,p,s)-1)\leq \frac{C}{p^{2}})) \land\\\operatorname{LocalProduct}(\operatorname{K}(M,N,c),\operatorname{P}(M,N,c),\operatorname{H}(e)) \land \operatorname{Analytic}(\operatorname{P}(M,N,c),\operatorname{H}(e))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/EulerGerm/GoldenCorrectedProduct.golden_corrected_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

E(M,N) consists of vectors u of M natural numbers with total degree between one and N inclusive. For c indexed by E(M,N), K(M,N,c,p,s) is L(p,s) multiplied by the product over u of (1-z^u)^c(u), where z^u is the product of z(j)^u(j). P(M,N,c,s) is the product of K over all primes. Omitted final arguments denote functions of those arguments.

LocalProduct(K,P,H) means that products over finite sets of primes, directed by inclusion, converge locally uniformly to P on H. The integers c are chosen before e. The degree cutoff forces e > 0. Both cutoffs allow equality, and either index set may be empty.

Apply finite integer Euler cancellation to one plus the sum of the M coordinates with all linear coefficients one. After clearing denominators, the polynomial error has total degree at least N+1 in each of its terms. Each coordinate has weight at least phi squared. Thus the least possible weight allowed by degree alone is (N+1) phi squared when M > 0, attained by z(0)^(N+1) since beta(1) = phi squared. The condition (N+1)e phi^2 >= 2 is exactly what forces inverse-square decay from this information alone. For an empty set of coordinates or a polynomial in which the lightest terms cancel, a weaker condition may suffice. Exploiting such cancellations requires tracking the weights of the surviving terms.

The tail estimate supplies an analytic perturbation with constant 1/(1-q(e)). The corrected deviation is bounded by C/p^2 uniformly in p and s. At p = 2 and s = e+1 this bound already implies C >= 0. Summability of the inverse prime squares gives local uniform convergence, and the holomorphic finite products have a holomorphic limit.

For any fixed e > 0 both left sides of the cutoffs grow without bound as their respective orders grow. The product may have zeros. Recovering a meromorphic continuation of the original germ also requires restoring the zeta factors and comparing representatives on overlaps.

## References

- Truth anchor: `D5/S3/Analytic/EulerGerm/GoldenCorrectedProduct.golden_corrected_product`
- Truth anchor: `D5/S3/Analytic/EulerGerm/GoldenCorrectedProduct.golden_tail_uniform`
- Dependency: [D5/S3/Analytic/EulerGerm/FiniteIntegerEulerCancellation](FiniteIntegerEulerCancellation.md)
- Dependency: [D5/S3/Analytic/EulerGerm/GoldenGermNextExponentPattern](GoldenGermNextExponentPattern.md)
- Dependency: [D5/S3/Analytic/EulerGerm/LocalFactorZeroDivisor](LocalFactorZeroDivisor.md)
