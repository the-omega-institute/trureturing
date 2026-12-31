# Meromorphic continuation of the golden Euler germ

## Abstract

The golden Euler germ has a unique meromorphic representative in normal form on the open right half-plane.

**Definition 1.1 (Weight of a correction mode).**

$$\forall M\in \mathbb{N}, \forall N\in \mathbb{N}, \forall u\in \operatorname{E}(M,N), \operatorname{weight}(u)=\sum_{0\leq j<M}\operatorname{u}(j)\operatorname{beta}(j+1)$$

*Formalization.* `D5/S3/Analytic/EulerGerm/GoldenGermContinuation.modeWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Let phi be the golden ratio and beta(v) = floor((v+1)phi) - 1 - v(1-phi). E(M,N) consists of vectors of M natural numbers with total degree from one to N inclusive. Coordinates start at zero. Since beta(j+1) is at least phi squared plus j, every weight is at least phi squared.

**Theorem 1.2 (Restoration by a finite product of signed zeta powers).**

$$\begin{aligned}\forall M\in \mathbb{N}, \forall N\in \mathbb{N}, \forall c:\operatorname{E}(M,N)\to \mathbb{Z}, \forall s\in \operatorname{H}(\frac{1}{\varphi^{2}}), \\\operatorname{G}(s)=(\prod_{u\in \operatorname{E}(M,N)}\operatorname{zeta}(\operatorname{weight}(u)s)^{\operatorname{c}(u)}) \times \prod_{p\in \operatorname{Primes}}\operatorname{K}(M,N,c,p,s)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/EulerGerm/GoldenGermContinuation.golden_germ_factorization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write H(a) for Re(s) > a. The local factor L(p,s) sums p^(-s beta(v)) over natural v starting at zero. G(s) is the product of L(p,s) over all primes p. For a mode u the monomial evaluated at the prime p equals p^(-s weight(u)), by addition of the exponents. K(M,N,c,p,s) multiplies L(p,s) by the product of (1-p^(-s weight(u)))^c(u) over E(M,N).

On H(1/phi^2) each scaled argument has real part greater than one. The Euler product for zeta has a nonzero limit there, so inversion and every integer power commute with the limit over finite prime sets. Multiplying these limits into the convergent product for G gives the product of K. Only the finite zeta product is cancelled. The identity includes empty mode sets and permits zeros of G.

**Theorem 1.3 (Existence and uniqueness on the right half-plane).**

$$\begin{aligned}\exists Z:\mathbb{C}\to \mathbb{C}, \operatorname{Meromorphic}(Z,\operatorname{H}(0)) \land \operatorname{Normal}(Z,\operatorname{H}(0)) \land\\(\forall s\in \operatorname{H}(\frac{1}{\varphi^{2}}), \operatorname{Z}(s)=\operatorname{G}(s)) \land\\(\forall W:\mathbb{C}\to \mathbb{C}, \operatorname{Normal}(W,\operatorname{H}(0)) \implies (\forall s\in \operatorname{H}(\frac{1}{\varphi^{2}}), \operatorname{W}(s)=\operatorname{G}(s)) \implies\\\forall s\in \operatorname{H}(0), \operatorname{W}(s)=\operatorname{Z}(s))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/EulerGerm/GoldenGermContinuation.golden_germ_continuation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Meromorphic and Normal denote meromorphy and meromorphy in normal form on the indicated open set. Normal form takes the analytic extension value at removable singularities and zero at poles.

Given e > 0 choose M and N so that e beta(M+1) and (N+1)e phi^2 are both at least two. Finite Euler cancellation supplies integers c for which K differs from one by at most C/p^2 on H(e), with an analytic product there. Every signed zeta power is meromorphic on the plane since (s-1) zeta(s) extends to an entire function. Normalize the product of the two parts on H(e). On the original domain it agrees with G, which is analytic there.

Two such representatives coincide on H(max(e,f)) by the identity principle applied from H(max(e,f,1/phi^2)). At s in H(0) take e = Re(s)/2. The resulting function agrees locally with a single representative and therefore has normal form. The same identity principle gives uniqueness on H(0). Values outside H(0) are free. This argument does not locate the zeros.

## References

- Truth anchor: `D5/S3/Analytic/EulerGerm/GoldenGermContinuation.golden_germ_continuation`
- Truth anchor: `D5/S3/Analytic/EulerGerm/GoldenGermContinuation.golden_germ_factorization`
- Truth anchor: `D5/S3/Analytic/EulerGerm/GoldenGermContinuation.modeWeight`
- Dependency: [D5/S3/Analytic/EulerGerm/GoldenCorrectedProduct](GoldenCorrectedProduct.md)
- Dependency: [D5/S3/Analytic/Isolation/MeromorphicContinuationUniqueness](../Isolation/MeromorphicContinuationUniqueness.md)
