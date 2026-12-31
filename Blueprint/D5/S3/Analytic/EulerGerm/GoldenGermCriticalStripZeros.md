# Zeros and real orders of the golden Euler germ

## Abstract

Two zeta factors and two small primes detect all nonreal zeros on the closed critical half-plane of the golden Euler germ.

Write a = phi^2, b = phi^3, D = 2a and h = 1/phi^4. Here phi is the golden ratio and H(t) is the open half-plane Re(s) > t. The local factor L(p,s) is the sum of p^(-s beta(v)) for v starting at zero, with beta(v) = floor((v+1)phi) - 1 - v(1-phi). G is the prime product of L.

E(M,N) consists of M natural coordinates, starting at index zero, of total degree between one and N inclusive. A mode u has weight w(u) equal to the sum of u(j) beta(j+1). Multiply each L by the finite product of (1-p^(-s w(u)))^c(u) over E to obtain K. Write P(M,N,c,s) for the prime product of K and Abs(M,N,c,s) for summability of |K-1| over the primes P.

**Theorem 1.1 (Detection by a local zero).**

$$\begin{aligned}\forall M\in \mathbb{N}, \forall N\in \mathbb{N}, \forall c:\operatorname{E}(M,N)\to \mathbb{Z}, \forall s\in \mathbb{C}, \operatorname{Abs}(M,N,c,s) \implies\\\operatorname{P}(M,N,c,s)=0 \iff \exists p\in \mathbb{P}, \operatorname{L}(p,s)=0\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/EulerGerm/GoldenGermCriticalStripZeros.golden_corrected_product_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A zero local factor kills the product. Conversely, if every local sum is nonzero, even the one at two must converge. Its terms can tend to zero only for positive real part. There every monomial has modulus below one, so each signed correction is nonzero. Absolute summability then excludes a zero limit. Integer powers alone give no such bound.

**Theorem 1.2 (The certified product includes the cutoff).**

$$\begin{aligned}\forall M\in \mathbb{N}, \forall N\in \mathbb{N}, \exists c:\operatorname{E}(M,N)\to \mathbb{Z}, \forall s\in \mathbb{C}, \\2\leq \operatorname{Re}(s)\operatorname{beta}(M+1) \land 2\leq (N+1)\operatorname{Re}(s)a \implies\\\operatorname{Abs}(M,N,c,s) \land (\operatorname{P}(M,N,c,s)=0 \iff \exists p\in \mathbb{P}, \operatorname{L}(p,s)=0)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/EulerGerm/GoldenGermCriticalStripZeros.golden_corrected_closed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For fixed M and N the frozen uniform product chooses its coefficients before the cutoff. Set the cutoff equal to Re(s). It is positive by the second inequality. For each p, continuity extends the same bound C/p^2 on |K-1| to the boundary. The majorant sums over all primes.

**Theorem 1.3 (Strict real lower bound).**

$$\begin{aligned}\forall r\in \mathbb{R}, 0<r \implies (\forall p\in \mathbb{P}, 1<\operatorname{Re}(\operatorname{L}(p,r))) \land\\(\forall M\in \mathbb{N}, \forall N\in \mathbb{N}, \forall c:\operatorname{E}(M,N)\to \mathbb{Z}, \operatorname{Abs}(M,N,c,r) \implies \operatorname{P}(M,N,c,r)\neq 0)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/EulerGerm/GoldenGermCriticalStripZeros.golden_real_factors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The constant term contributes one. The convergent real tail has positive terms, including the first excited mode. The local zero criterion therefore rules out any zero of a corrected product satisfying Abs.

**Theorem 1.4 (Only two primes remain).**

$$\begin{aligned}\forall s\in \mathbb{C}, \frac{1}{D}\leq \operatorname{Re}(s) \implies\\(\exists p\in \mathbb{P}, \operatorname{L}(p,s)=0) \iff (\operatorname{L}(2,s)=0 \lor \operatorname{L}(3,s)=0)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/EulerGerm/GoldenGermCriticalStripZeros.golden_local_zeros` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For p at least five the critical-line estimate bounds the norm sum of the excited modes strictly below one. Each majorant decreases as the real part increases. Primality leaves two and three as the only cases.

**Theorem 1.5 (Signs and exact low weights).**

$$\begin{aligned}\forall M\in \mathbb{N}, \forall N\in \mathbb{N}, \forall c:\operatorname{E}(M,N)\to \mathbb{Z}, \operatorname{Pure}(M,N,c) \implies \forall u\in \operatorname{E}(M,N), \\(\operatorname{deg}(u)=1 \implies \operatorname{c}(u)=1) \land\\(\operatorname{c}(u)<0 \implies 2\leq \operatorname{deg}(u) \land D\leq \operatorname{w}(u)) \land\\(\operatorname{w}(u)\leq D \iff \exists j\in \operatorname{Fin}(M),\\(u=\operatorname{e}(j) \land j\leq 1 \land \operatorname{c}(u)=1 \land \operatorname{w}(u)=\operatorname{A}(j)) \lor\\(u=2\operatorname{e}(j) \land j=0 \land \operatorname{c}(u)=-1 \land \operatorname{w}(u)=D))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/EulerGerm/GoldenGermCriticalStripZeros.golden_cancellation_modes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write R for the polynomial (1 + sum Xj) times the product of (1-X^u)^max(c(u),0), minus the product with c replaced by -c. Pure(M,N,c) requires the coefficient of Xj^k in R to vanish for each j and each k from one through min(N,2). Write e(j) for the unit vector and A(j) for a at zero and b elsewhere.

For a polynomial with constant one record its pure linear and quadratic coefficients as -x and x(x-1)/2 - y. Multiplication adds the pairs (x,y). The linear polynomial contributes (-1,1), forcing c(e(j)) = 1 and c(2e(j)) = -1 when these modes occur. The weight is at least a times the degree plus the sum of j u(j). At degree two equality with D forces support at zero. At degree one use beta(1) = a, beta(2) = b and beta(3) = phi^4 > D, followed by strictly positive gaps.

Agreement means Z equals G throughout H(1/a). Normal and Meromorphic refer to H(h), with Normal requiring meromorphic normal form. The unique normal continuation on H(0) satisfies both by restriction. The second-order factorization on H(1/a) compares Z to zeta(as) zeta(bs) times the inverse of zeta(Ds) times the analytic remainder. The identity theorem for normal representatives gives equality on punctured neighborhoods throughout H(h).

**Theorem 1.6 (Analyticity, zero classification and realization).**

$$\begin{aligned}\forall Z:\mathbb{C}\to \mathbb{C}, \operatorname{Normal}(Z) \land \operatorname{Agreement}(Z) \implies\\(\forall s\in \mathbb{C}, \frac{1}{D}\leq \operatorname{Re}(s) \land \operatorname{Im}(s)\neq 0 \implies\\\operatorname{Analytic}(Z,s) \land (\operatorname{Z}(s)=0 \iff\\\operatorname{zeta}(as)=0 \lor \operatorname{zeta}(bs)=0 \lor \operatorname{L}(2,s)=0 \lor \operatorname{L}(3,s)=0)) \land\\(\forall r\in \mathbb{C}, \operatorname{zeta}(r)=0 \land \frac{1}{2}\leq \operatorname{Re}(r) \implies\\\operatorname{Analytic}(Z,\frac{r}{a}) \land \operatorname{Z}(\frac{r}{a})=0)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/EulerGerm/GoldenGermCriticalStripZeros.golden_germ_critical_halfplane_zeros` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For M = N = 2 retain just the three low modes of the cancellation certificate. With t = p^(-as), their common factor (1-t)/(1-t^2) equals 1/(1+t). The result is exactly the frozen second-order remainder, whose local deviations are absolutely summable on H(h).

Away from the real axis none of the three arguments is one. Re(Ds) is at least one, so the denominator is nonzero by the unconditional zeta theorem including the boundary. Normal form restores the analytic value. A zeta zero of real part at least one half is nonreal by positive-real nonvanishing, and division by a realizes it. Analytic(Z,s) denotes complex analyticity at s. The alternatives may overlap.

**Theorem 1.7 (The complete real divisor above h).**

$$\begin{aligned}\forall Z:\mathbb{C}\to \mathbb{C}, \operatorname{Meromorphic}(Z) \land \operatorname{Agreement}(Z) \implies\\\operatorname{Order}(Z,\frac{1}{a})=-1 \land \operatorname{Order}(Z,\frac{1}{b})=-1 \land \operatorname{Order}(Z,\frac{1}{D})=1 \land\\(\forall r\in \mathbb{R}, h<r \land r\neq \frac{1}{a} \land r\neq \frac{1}{b} \land r\neq \frac{1}{D} \implies\\\operatorname{Order}(Z,r)=0)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/EulerGerm/GoldenGermCriticalStripZeros.golden_germ_real_axis_singularities` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Order denotes meromorphic order, so negative one means a simple pole. At one the completed product (s-1) zeta(s) has value one. A nonzero linear scaling preserves order. Each positive real argument away from one contributes order zero, as does the remainder by local positivity. The three distinct scalings therefore give two simple poles and a simple zero. Punctured equality suffices for all orders.

## References

- Truth anchor: `D5/S3/Analytic/EulerGerm/GoldenGermCriticalStripZeros.golden_cancellation_modes`
- Truth anchor: `D5/S3/Analytic/EulerGerm/GoldenGermCriticalStripZeros.golden_corrected_closed`
- Truth anchor: `D5/S3/Analytic/EulerGerm/GoldenGermCriticalStripZeros.golden_corrected_product_zero_iff`
- Truth anchor: `D5/S3/Analytic/EulerGerm/GoldenGermCriticalStripZeros.golden_germ_critical_halfplane_zeros`
- Truth anchor: `D5/S3/Analytic/EulerGerm/GoldenGermCriticalStripZeros.golden_germ_real_axis_singularities`
- Truth anchor: `D5/S3/Analytic/EulerGerm/GoldenGermCriticalStripZeros.golden_local_zeros`
- Truth anchor: `D5/S3/Analytic/EulerGerm/GoldenGermCriticalStripZeros.golden_real_factors`
- Dependency: [D5/S3/Analytic/EulerGerm/GoldenGermContinuation](GoldenGermContinuation.md)
- Dependency: [D5/S3/Analytic/EulerGerm/GoldenGermSecondOrderRealAxisSign](GoldenGermSecondOrderRealAxisSign.md)
- Dependency: [D5/S3/Analytic/EulerGerm/LocalFactorCriticalLineNonvanishing](LocalFactorCriticalLineNonvanishing.md)
