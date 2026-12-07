# The finite Balazard dual Gram

## Abstract

The logarithmic Balazard rank-one correction preserves a uniform finite Gram bound.

For m at least one, put eta_m = (m+1) log(m+1) - 2m log m + (m-1) log(m-1), with the last summand taken as zero when m=1. Thus eta_1 = 2 log 2. For M natural and a complex sequence z, set A_M(z) = sum from j=1 to M of |z_j| squared. Set Q_M(z) equal to the sum from j=0 to M of |z_(j+1)-z_j| squared, plus the squared absolute value of the sum from j=1 to M of eta_j z_j.

**Theorem 1.1 (Uniform bound with both endpoints).**

$$\forall M\in \mathbb{N}, \forall z:\mathbb{N}\to \mathbb{C}, z_{0}=0\land z_{M+1}=0 \Rightarrow Q_{M}(z)\le 5A_{M}(z)$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Hilbert/BalazardFiniteGram.balazard_gram_le_five` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The difference energy is the quadratic form of the tridiagonal matrix L_M with diagonal 2 and adjacent entries -1. The second term is the concrete rank-one form eta eta*. The bound therefore states L_M + eta eta* <= 5 I. For M=1 the difference energy contains two copies of |z_1| squared; for M=0 it vanishes. Both endpoint conditions are necessary: at M=0, setting either z_0 or z_1 equal to one and the other equal to zero gives positive difference energy and zero coefficient energy.

A two-block decomposition of twice the logarithmic linear form uses the coefficients eta_j-eta_(j+1) and eta_j, paired respectively with z_j and z_j+z_(j-1). The latter block runs through j=M+1. Positivity, monotonicity and eta_m <= m/(m*m-1) for m >= 2 give a telescoping tail. Together with eta_1 <= 7/5 and 1/2 <= eta_2 <= 3/5, the eta square sum is at most 141/50, and the squared-difference sum is at most 117/100. Their sum is 399/100 < 4. Finite Cauchy-Schwarz and the parallelogram identity finish the estimate.

For real m>=2 define L4(m)=1/m+1/(6m^3)+1/(15m^5)+1/(28m^7), and U4(m)=L4(m)+1/(45m^7(m^2-1)). These are lower and upper bounds for the same logarithmic eta_m. The geometric expansion of 2(1-t)m/(m^2-t^2) leaves the nonnegative remainder 2(1-t)t^8/(m^7(m^2-t^2)); its integral is at most the added U4 term.

**Theorem 1.2 (The first logarithmic coordinate).**

$$eta_{1}=2log(2)$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Hilbert/BalazardFiniteGram.eta_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The term (m-1)log(m-1) is zero at m=1.

**Theorem 1.3 (Nonnegative logarithmic coordinates).**

$$\forall m\in\mathbb{R},m\ge1 \Rightarrow 0\le eta_{m}$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Hilbert/BalazardFiniteGram.eta_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The integral kernel is nonnegative on the unit interval.

**Theorem 1.4 (A decreasing logarithmic step).**

$$\forall m\in\mathbb{R},m\ge1 \Rightarrow eta_{m+1}\le eta_{m}$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Hilbert/BalazardFiniteGram.eta_antitone_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Compare the two integral kernels at the same t in (0,1).

**Theorem 1.5 (Four directed polynomial moments).**

$$\forall m\in\mathbb{R},m\ge2 \Rightarrow L4(m)\le eta_{m}\land eta_{m}\le U4(m)$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Hilbert/BalazardFiniteGram.eta_four_term_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Integrate the four polynomial moments and bound the complete positive remainder.

The logarithmic correction comes from the jump-functional dual system in Michel Balazard, An arithmetical function related to Baez-Duarte's criterion for the Riemann hypothesis, arXiv:1812.04309v1, Proposition 2. The coefficient estimates above give the uniform finite bound directly.

This is a finite quadratic-form estimate. Applying it to the actual half-line L2 Nyman synthesis also requires the inner-product and jump-readout identities for the dual vectors. The full synthesis coercivity bound with coefficient (75/pi^2)*N additionally requires Jordan complete-jump arithmetic and a limiting argument.

## References

- Truth anchor: `D5/S3/Observer/Hilbert/BalazardFiniteGram.balazard_gram_le_five`
- Truth anchor: `D5/S3/Observer/Hilbert/BalazardFiniteGram.eta_antitone_step`
- Truth anchor: `D5/S3/Observer/Hilbert/BalazardFiniteGram.eta_four_term_bounds`
- Truth anchor: `D5/S3/Observer/Hilbert/BalazardFiniteGram.eta_nonneg`
- Truth anchor: `D5/S3/Observer/Hilbert/BalazardFiniteGram.eta_one`
