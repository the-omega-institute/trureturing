# The finite Balazard dual Gram

## Abstract

The logarithmic Balazard rank-one correction preserves a uniform finite Gram bound.

For m at least one, put eta_m = (m+1) log(m+1) - 2m log m + (m-1) log(m-1), with the last summand taken as zero when m=1. Thus eta_1 = 2 log 2. For M natural and a complex sequence z, set A_M(z) = sum from j=1 to M of |z_j| squared. Set Q_M(z) equal to the sum from j=0 to M of |z_(j+1)-z_j| squared, plus the squared absolute value of the sum from j=1 to M of eta_j z_j.

**Theorem 1.1 (Uniform bound with both endpoints).**

$$\forall M\in \mathbb{N}, \forall z:\mathbb{N}\to \mathbb{C}, z_{0}=0\land z_{M+1}=0 \Rightarrow Q_{M}(z)\le \frac{64}{15}A_{M}(z)$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Hilbert/BalazardFilteredGram.balazard_gram_le_sixtyfour_fifteenths` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The difference energy is the quadratic form of the tridiagonal matrix L_M with diagonal 2 and adjacent entries -1. The second term is the concrete rank-one form eta eta*. The bound therefore states L_M + eta eta* <= (64/15) I. For M=1 the difference energy contains two copies of |z_1| squared; for M=0 it vanishes. Both endpoint conditions are necessary: at M=0, setting either z_0 or z_1 equal to one and the other equal to zero gives positive difference energy and zero coefficient energy.

Use r=3/5 and the finite alternating filter T_K(e,n)=sum for k<K of (-r)^k e_(n+k). For 1<=n<=M+1 the coefficients a_n=T_(M+18-n)(eta,n) satisfy a_n+r*a_(n+1)=eta_n for 1<=n<=M, and each coefficient retains at least seventeen filter terms. A directed fourteen-term estimate gives a_1<=115762/100000. For n>=2 a paired rational barrier gives a_n<=(5001/5000) times (5/(8n-3)-1/(48n^3)). A complete finite rational telescope bounds the sum of the latter squares by 75334796981/230784712704. The resulting value of r*sum a_n^2 is at most 26710822896871313429/26711193600000000000, strictly less than one. The finite exact-recurrence factorization then gives the result.

The logarithmic correction comes from the jump-functional dual system in Michel Balazard, An arithmetical function related to Baez-Duarte's criterion for the Riemann hypothesis, arXiv:1812.04309v1, Proposition 2. The coefficient estimates above give the uniform finite bound directly.

This is a finite quadratic-form estimate. Applying it to the actual half-line L2 Nyman synthesis also requires the inner-product and jump-readout identities for the dual vectors. The full synthesis coercivity bound with coefficient (64/pi^2)*N additionally requires Jordan complete-jump arithmetic and a limiting argument.

## References

- Truth anchor: `D5/S3/Observer/Hilbert/BalazardFilteredGram.balazard_gram_le_sixtyfour_fifteenths`
- Dependency: [D5/S3/Observer/Hilbert/BalazardFiniteFactorization](BalazardFiniteFactorization.md)
- Dependency: [D5/S3/Observer/Hilbert/BalazardFiniteGram](BalazardFiniteGram.md)
