# Bondi flux and the infrared memory spectrum

## Abstract

The sphere-averaged Bondi flux gives an exact mass balance. The angular memory spectrum has four translation modes, and a nonzero zero-frequency value forces a logarithmic infrared divergence.

The setting uses the round celestial sphere and a complex news profile. Satishchandran and Sorce give the characteristic graviton reference, and Chandrasekaran studies radiative gravitational data on intersecting null cones. The normalized Bondi mass equation is imposed on the profile. The angular part of the Christodoulou memory model is specified by its harmonic eigenvalues.

**Definition 1.1 (Sphere-averaged news flux).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.bondiFlux`

*Formalization.* `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.bondiFlux` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Gautam Satishchandran and Jonathan Sorce (2026). *Uniqueness of null-local modular flow*. DOI: [10.48550/arXiv.2607.20678](https://doi.org/10.48550/arXiv.2607.20678). URL: <https://arxiv.org/html/2607.20678v1>.

*Acknowledgement.* Venkatesa Chandrasekaran (2026). *An algebraic quantization of gravity from the null cone*. URL: <https://arxiv.org/html/2611.34924v1>.

*Commentary.*

Integrate the squared complex norm of the news on the round sphere and divide by its area 4π.

**Theorem 1.2 (Nonnegative news flux).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.bondiFlux_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.bondiFlux_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Gautam Satishchandran and Jonathan Sorce (2026). *Uniqueness of null-local modular flow*. DOI: [10.48550/arXiv.2607.20678](https://doi.org/10.48550/arXiv.2607.20678). URL: <https://arxiv.org/html/2607.20678v1>.

*Acknowledgement.* Venkatesa Chandrasekaran (2026). *An algebraic quantization of gravity from the null cone*. URL: <https://arxiv.org/html/2611.34924v1>.

*Commentary.*

The squared norm is pointwise nonnegative and the area normalization is positive.

**Theorem 1.3 (Zero flux for continuous news).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.bondiFlux_eq_zero_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.bondiFlux_eq_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Gautam Satishchandran and Jonathan Sorce (2026). *Uniqueness of null-local modular flow*. DOI: [10.48550/arXiv.2607.20678](https://doi.org/10.48550/arXiv.2607.20678). URL: <https://arxiv.org/html/2607.20678v1>.

*Acknowledgement.* Venkatesa Chandrasekaran (2026). *An algebraic quantization of gravity from the null cone*. URL: <https://arxiv.org/html/2611.34924v1>.

*Commentary.*

For continuous news the flux vanishes exactly when the profile vanishes everywhere. A nonzero value would remain bounded away from zero on an open set of positive round measure.

**Theorem 1.4 (Bondi mass monotonicity).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.bondi_mass_loss_nonpos`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.bondi_mass_loss_nonpos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Gautam Satishchandran and Jonathan Sorce (2026). *Uniqueness of null-local modular flow*. DOI: [10.48550/arXiv.2607.20678](https://doi.org/10.48550/arXiv.2607.20678). URL: <https://arxiv.org/html/2607.20678v1>.

*Acknowledgement.* Venkatesa Chandrasekaran (2026). *An algebraic quantization of gravity from the null cone*. URL: <https://arxiv.org/html/2611.34924v1>.

*Commentary.*

A mass with derivative equal to minus the news flux at each time is antitone.

**Theorem 1.5 (Integrated mass balance).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.bondi_energy_balance`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.bondi_energy_balance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Gautam Satishchandran and Jonathan Sorce (2026). *Uniqueness of null-local modular flow*. DOI: [10.48550/arXiv.2607.20678](https://doi.org/10.48550/arXiv.2607.20678). URL: <https://arxiv.org/html/2607.20678v1>.

*Acknowledgement.* Venkatesa Chandrasekaran (2026). *An algebraic quantization of gravity from the null cone*. URL: <https://arxiv.org/html/2611.34924v1>.

*Commentary.*

For a continuously differentiable mass obeying the mass equation, the mass at a minus the mass at b equals the oriented integral of the news flux from a to b.

**Theorem 1.6 (Nonnegative radiated energy).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.bondi_energy_radiated_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.bondi_energy_radiated_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Gautam Satishchandran and Jonathan Sorce (2026). *Uniqueness of null-local modular flow*. DOI: [10.48550/arXiv.2607.20678](https://doi.org/10.48550/arXiv.2607.20678). URL: <https://arxiv.org/html/2607.20678v1>.

*Acknowledgement.* Venkatesa Chandrasekaran (2026). *An algebraic quantization of gravity from the null cone*. URL: <https://arxiv.org/html/2611.34924v1>.

*Commentary.*

For a ≤ b the integral of the news flux from a to b is nonnegative.

**Theorem 1.7 (Strict mass decrease).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.bondi_strict_mass_loss_of_nonzero_news`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.bondi_strict_mass_loss_of_nonzero_news` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Gautam Satishchandran and Jonathan Sorce (2026). *Uniqueness of null-local modular flow*. DOI: [10.48550/arXiv.2607.20678](https://doi.org/10.48550/arXiv.2607.20678). URL: <https://arxiv.org/html/2607.20678v1>.

*Acknowledgement.* Venkatesa Chandrasekaran (2026). *An algebraic quantization of gravity from the null cone*. URL: <https://arxiv.org/html/2611.34924v1>.

*Commentary.*

Suppose the mass equation holds and the news is jointly continuous. If it is nonzero as an angular profile at an interior time between a and b, then the mass at b is strictly less than at a. The flux stays positive on an interval around that time.

**Definition 1.8 (Memory elliptic eigenvalue).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.memoryEllipticEigenvalue`

*Formalization.* `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.memoryEllipticEigenvalue` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Gautam Satishchandran and Jonathan Sorce (2026). *Uniqueness of null-local modular flow*. DOI: [10.48550/arXiv.2607.20678](https://doi.org/10.48550/arXiv.2607.20678). URL: <https://arxiv.org/html/2607.20678v1>.

*Acknowledgement.* Venkatesa Chandrasekaran (2026). *An algebraic quantization of gravity from the null cone*. URL: <https://arxiv.org/html/2611.34924v1>.

*Commentary.*

In degree ℓ the eigenvalue of the spherical harmonic model for D²(D² + 2) is ℓ(ℓ + 1)(ℓ − 1)(ℓ + 2).

**Theorem 1.9 (Translation kernel).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.memoryElliptic_zero_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.memoryElliptic_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Gautam Satishchandran and Jonathan Sorce (2026). *Uniqueness of null-local modular flow*. DOI: [10.48550/arXiv.2607.20678](https://doi.org/10.48550/arXiv.2607.20678). URL: <https://arxiv.org/html/2607.20678v1>.

*Acknowledgement.* Venkatesa Chandrasekaran (2026). *An algebraic quantization of gravity from the null cone*. URL: <https://arxiv.org/html/2611.34924v1>.

*Commentary.*

The eigenvalue vanishes exactly in degrees zero and one.

**Theorem 1.10 (Positive supertranslation modes).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.memoryElliptic_pos_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.memoryElliptic_pos_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Gautam Satishchandran and Jonathan Sorce (2026). *Uniqueness of null-local modular flow*. DOI: [10.48550/arXiv.2607.20678](https://doi.org/10.48550/arXiv.2607.20678). URL: <https://arxiv.org/html/2607.20678v1>.

*Acknowledgement.* Venkatesa Chandrasekaran (2026). *An algebraic quantization of gravity from the null cone*. URL: <https://arxiv.org/html/2611.34924v1>.

*Commentary.*

The eigenvalue is positive exactly in degrees at least two.

**Theorem 1.11 (Translation multiplicity).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.poincare_translation_dim_eq_four`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.poincare_translation_dim_eq_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Gautam Satishchandran and Jonathan Sorce (2026). *Uniqueness of null-local modular flow*. DOI: [10.48550/arXiv.2607.20678](https://doi.org/10.48550/arXiv.2607.20678). URL: <https://arxiv.org/html/2607.20678v1>.

*Acknowledgement.* Venkatesa Chandrasekaran (2026). *An algebraic quantization of gravity from the null cone*. URL: <https://arxiv.org/html/2611.34924v1>.

*Commentary.*

The four-dimensional harmonic multiplicity is 2ℓ + 1. The two kernel degrees therefore have total multiplicity 1 + 3 = 4.

**Theorem 1.12 (Square-summable inverse eigenvalues).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.memoryGreenSq_summable`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.memoryGreenSq_summable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Gautam Satishchandran and Jonathan Sorce (2026). *Uniqueness of null-local modular flow*. DOI: [10.48550/arXiv.2607.20678](https://doi.org/10.48550/arXiv.2607.20678). URL: <https://arxiv.org/html/2607.20678v1>.

*Acknowledgement.* Venkatesa Chandrasekaran (2026). *An algebraic quantization of gravity from the null cone*. URL: <https://arxiv.org/html/2611.34924v1>.

*Commentary.*

Starting at degree two, the multiplicity divided by the squared eigenvalue is summable. The eigenvalue is at least ℓ⁴/2 and the multiplicity is at most 3ℓ, giving the summable bound 12/ℓ⁷. This is the Hilbert–Schmidt sum for the diagonal inverse.

**Definition 1.13 (Frequency-space density).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.irDensity`

*Formalization.* `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.irDensity` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Gautam Satishchandran and Jonathan Sorce (2026). *Uniqueness of null-local modular flow*. DOI: [10.48550/arXiv.2607.20678](https://doi.org/10.48550/arXiv.2607.20678). URL: <https://arxiv.org/html/2607.20678v1>.

*Acknowledgement.* Venkatesa Chandrasekaran (2026). *An algebraic quantization of gravity from the null cone*. URL: <https://arxiv.org/html/2611.34924v1>.

*Commentary.*

At positive frequency ω use the squared complex norm of the profile divided by ω.

**Theorem 1.14 (Infrared divergence at nonzero memory).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.nonzero_memory_ir_diverges`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.nonzero_memory_ir_diverges` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Gautam Satishchandran and Jonathan Sorce (2026). *Uniqueness of null-local modular flow*. DOI: [10.48550/arXiv.2607.20678](https://doi.org/10.48550/arXiv.2607.20678). URL: <https://arxiv.org/html/2607.20678v1>.

*Acknowledgement.* Venkatesa Chandrasekaran (2026). *An algebraic quantization of gravity from the null cone*. URL: <https://arxiv.org/html/2611.34924v1>.

*Commentary.*

For a continuous profile with nonzero value at zero and any positive upper cutoff Λ, there are a positive constant a and 0 < δ ≤ Λ such that the integral from ε to Λ is at least a log(δ/ε) when 0 < ε < δ. Continuity gives a positive lower bound on the squared norm near zero. The cutoff integrals tend to positive infinity as ε decreases to zero, and the density is nonintegrable on (0, Λ).

**Theorem 1.15 (Hölder vanishing makes the density integrable).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.zero_memory_ir_integrable`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.zero_memory_ir_integrable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Gautam Satishchandran and Jonathan Sorce (2026). *Uniqueness of null-local modular flow*. DOI: [10.48550/arXiv.2607.20678](https://doi.org/10.48550/arXiv.2607.20678). URL: <https://arxiv.org/html/2607.20678v1>.

*Acknowledgement.* Venkatesa Chandrasekaran (2026). *An algebraic quantization of gravity from the null cone*. URL: <https://arxiv.org/html/2611.34924v1>.

*Commentary.*

For a profile continuous on [0, Λ] with Λ > 0, a bound by Cωᵅ in norm on (0, Λ), with α > 0, gives an integrable majorant C²ω^(2α − 1).

**Theorem 1.16 (Exact dyadic weight).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.dyadic_memory_bin_weight`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.dyadic_memory_bin_weight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Gautam Satishchandran and Jonathan Sorce (2026). *Uniqueness of null-local modular flow*. DOI: [10.48550/arXiv.2607.20678](https://doi.org/10.48550/arXiv.2607.20678). URL: <https://arxiv.org/html/2607.20678v1>.

*Acknowledgement.* Venkatesa Chandrasekaran (2026). *An algebraic quantization of gravity from the null cone*. URL: <https://arxiv.org/html/2611.34924v1>.

*Commentary.*

The integral of the reciprocal frequency from 2^(−k−1) to 2^(−k) is log 2 for each natural-number k.

**Definition 1.17 (Dyadic memory profile).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.dyadicMemoryProfile`

*Formalization.* `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.dyadicMemoryProfile` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Gautam Satishchandran and Jonathan Sorce (2026). *Uniqueness of null-local modular flow*. DOI: [10.48550/arXiv.2607.20678](https://doi.org/10.48550/arXiv.2607.20678). URL: <https://arxiv.org/html/2607.20678v1>.

*Acknowledgement.* Venkatesa Chandrasekaran (2026). *An algebraic quantization of gravity from the null cone*. URL: <https://arxiv.org/html/2611.34924v1>.

*Commentary.*

Assign the same coefficient m√(log 2) to every dyadic frequency bin for a real parameter m.

**Theorem 1.18 (Nonzero memory has infinite squared norm).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.dyadic_memory_not_summable_sq`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.dyadic_memory_not_summable_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Gautam Satishchandran and Jonathan Sorce (2026). *Uniqueness of null-local modular flow*. DOI: [10.48550/arXiv.2607.20678](https://doi.org/10.48550/arXiv.2607.20678). URL: <https://arxiv.org/html/2607.20678v1>.

*Acknowledgement.* Venkatesa Chandrasekaran (2026). *An algebraic quantization of gravity from the null cone*. URL: <https://arxiv.org/html/2611.34924v1>.

*Commentary.*

A nonzero parameter gives the same positive squared norm on every bin and hence a divergent sum.

**Theorem 1.19 (Exact equivalence for two dyadic profiles).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.dyadic_memory_diff_summable_sq_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.dyadic_memory_diff_summable_sq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Gautam Satishchandran and Jonathan Sorce (2026). *Uniqueness of null-local modular flow*. DOI: [10.48550/arXiv.2607.20678](https://doi.org/10.48550/arXiv.2607.20678). URL: <https://arxiv.org/html/2607.20678v1>.

*Acknowledgement.* Venkatesa Chandrasekaran (2026). *An algebraic quantization of gravity from the null cone*. URL: <https://arxiv.org/html/2611.34924v1>.

*Commentary.*

The squared norms of the pointwise difference are summable exactly when the two real parameters agree.

## Sharp harmonic cutoff for sparse linearized horizon memory

For the leading Schwarzschild horizon model, equations (26)–(27) of Cipriani, Donnay, Heissenberg and Herres give the tracefree symmetrized gradient of Y=grad y+*grad z. For an entry direction a, take g_a(n)=log(1−a·n), y=8GME g_a, and z=−2G(L·n)g_a, with E>0 and L tangent at a. Consider exact tensor harmonic data of degrees 2 through K for linear superpositions of at most m distinct events and known G,M. The least cutoff reconstructing all (a,E,L) up to permutation is K=3 for m=1 or 2, K=4 for m=3, K=5 for m=4, and K=m for m≥5.

Horizon model and recovery references in `D5/L/Observer/ciprianidonnayheissenbergherres2026horizonmemory`.

Use Δ with eigenvalue −ℓ(ℓ+1) on degree ℓ. Away from a the Laplacian of g_a is −1 and the flux across a small circle tends to 4π, giving Δg_a=−1+4πδ_a. The tracefree Hessian on degree ℓ has squared operator norm ℓ(ℓ+1)(ℓ(ℓ+1)−2)/2 by the sphere Bochner identity. Its magnetic rotation has the same multiplier, and electric and magnetic tensor harmonics separate by parity. Thus the electric coefficients give μ(q)=ΣE_i q(a_i) for every scalar harmonic q in the observed band.

For the magnetic coefficients put f_L(n)=L·n, with Δf_L=−2f_L and f_L(a)=0. The Leibniz rule and ∇f_L·∇(a·n)=−f_L(a·n) give (Δ+2)(f_Lg_a)=2f_L/(1−a·n)−3f_L. The derivative in source direction L is D_L^a g_a=−f_L/(1−a·n). It holds distributionally by differentiating rotations on smooth tests and integrating by parts away from a disk, whose boundary error tends to zero as r log r. Hence Δ(Δ+2)(f_L g_a)=−8πD_L^aδ_a+6f_L, where D_L^aδ_a(q)=D_L q(a). The degree-one term vanishes on the observed band and both spectral factors are nonzero there. This reduces the magnetic data to ΣD_{L_i}q(a_i).

Let V_d be sphere restrictions of real polynomials of degree at most d. The harmonic decomposition gives dimension (d+1)². The difference ν of two electric candidates has k≤2m nodes. Since its moments of degrees 2 through K vanish, its restriction to V_K equals integration against an affine density f, chosen by matching the constant and linear moments. When d=⌊(K−1)/2⌋ satisfies (d+1)²>k, choose a nonzero p∈V_d vanishing on all k nodes. Then p²f∈V_K and 0=ν(p²f)=∫p²f². An affine f that vanishes where p is nonzero vanishes identically. This gives the claimed cutoffs for m=1,4,7 and m≥9.

For (m,K)=(2,3) and (5,5), set d=1 and 2 respectively and suppose f=c+sz≠0 after rotation. Compress multiplication by fh to V_d and call the compression C_h. Put B=C_f, X=C_x and Y=C_y. The f² compression B is positive definite. The real skew matrix with upper blocks B,X,Y in positions (1,2),(1,3),(2,3) is a sum over nodes of rank-one evaluation matrices tensored with rank-at-most-two scalar skew matrices. Its rank is at most 2k. All entries use degrees at most 2d+1. The leading two-by-two block is invertible and its Schur complement gives rank 2 dim V_d plus rank(X B⁻¹Y−Y B⁻¹X).

After complexification set w=x+iy. The latter rank is that of C_w̄ B⁻¹ C_w−C_w B⁻¹ C_w̄, which preserves each azimuthal order. At d=1, C_w from order zero to one is nonzero since ⟨w,C_w f⟩=∫f²|w|²>0. At top order only one term of the commutator can survive, and the opposite order gives its conjugate. The rank is at least two. At d=2, the order-one to order-two map is nonzero by the test pair wf,w². The order-zero to order-one map is onto: each order-one vector has form wp(z) with deg p≤1 and the test fp has pairing ∫f²|wp|²>0 for nonzero p. On order two the lowering-then-raising term is nonzero. On order one that term is positive definite and the raising-then-lowering term has rank one. Both orders and their negatives contribute, so the rank is at least four. This forces k≥5 at d=1 and k≥11 at d=2, contradicting the sparsity bounds.

For (m,K)=(3,4),(6,6),(8,8), take d=2,3,4 and compress f to V_d. The atomic form has rank at most k. In the order-j space the compression of z is a tridiagonal matrix of size d−|j|+1, zero diagonal and off-diagonal entries √((ℓ²−j²)/(4ℓ²−1)) for transitions ℓ−1 to ℓ, by the spherical-harmonic recurrence. Its eigenvalues are simple by tridiagonal irreducibility, with zero exactly in odd-sized blocks. For d=2 the characteristic polynomials by absolute order, up to scalars, are t(5t²−3), 5t²−1 and t. For d=3 they are 35t⁴−30t²+3, t(7t²−3), 7t²−1 and t. Nonzero roots across different absolute orders are disjoint, so f=c+sz with c≠0 gives nullity at most two and rank greater than 2m. The nonzero constant case also has full rank.

For d=2 and 3 with f=sz and s≠0, the rank is exactly 6 and 12. The assumed node bound therefore forces the evaluation map from V_d onto the k node values to be surjective. In the factorization of the compression as evaluation adjoint, invertible diagonal weights and evaluation, its kernel is then exactly the kernel of evaluation. The extremal harmonic w^d lies in that kernel because the extremal azimuthal block of z is zero. Hence all nodes would lie at the poles, contradicting k=6 or 12. For d=4 the nullity is five when c=0. When c≠0 the two extreme order-four blocks contribute no kernel and at most seven other orders contribute one each. Both bounds force rank greater than 16. This finishes the missing affine moments in every case.

Once f=0, isolate any node using a product of affine planes through disjoint pairs of the other nodes and a factor for a possible leftover singleton. Every plane can avoid the chosen node because a line meets the sphere at most twice. The product degree is at most ⌈(k−1)/2⌉≤m. Its evaluation forces the node weight to vanish. Thus the supports and positive energies agree. For the magnetic difference on this fixed support, choose a nonzero p∈V_⌊(K−1)/2⌋ vanishing at the at-most-m nodes, since its dimension exceeds m at all the listed cutoffs. The tangent derivative of p²f vanishes at every node, again forcing f=0. To isolate tangent V_i, use q(n)=(w·n)∏_{j≠i}(1−a_j·n) with w tangent at a_i. Its derivative vanishes at all other nodes and at a_i equals (w·V_i) times a positive factor. Its degree is at most m, proving magnetic uniqueness.

For sharpness at m=1,2, equal-energy radial events at antipodal directions have the same quadrupole and zero magnetic data. For m=3,4, use regular m-gons at latitudes ±√(3/5) with equal weights and the same longitudes. Through degree m only azimuthal orders zero and ±m can survive. The ±m terms at degree m are even under equatorial reflection. The only odd zonal term in degrees 2 through m is P₃(z)=z(5z²−3)/2 and it vanishes at both latitudes. These distinct supports have identical electric moments and zero magnetic moments. For m≥5 choose two differently rotated equal-weight equatorial regular m-gons. Below degree m only order zero survives, so they agree at every observed degree up to m−1. These tests assume exact coefficients and the stated linear superposition model.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.bondiFlux`
- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.bondiFlux_eq_zero_iff`
- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.bondiFlux_nonneg`
- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.bondi_energy_balance`
- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.bondi_energy_radiated_nonneg`
- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.bondi_mass_loss_nonpos`
- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.bondi_strict_mass_loss_of_nonzero_news`
- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.dyadicMemoryProfile`
- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.dyadic_memory_bin_weight`
- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.dyadic_memory_diff_summable_sq_iff`
- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.dyadic_memory_not_summable_sq`
- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.irDensity`
- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.memoryEllipticEigenvalue`
- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.memoryElliptic_pos_iff`
- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.memoryElliptic_zero_iff`
- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.memoryGreenSq_summable`
- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.nonzero_memory_ir_diverges`
- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.poincare_translation_dim_eq_four`
- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/NullMemoryBMS4D.zero_memory_ir_integrable`
- Dependency: [D5/S3/Quantum/Analysis/NullConeGravity/NullDiamondDimensionThreshold](NullDiamondDimensionThreshold.md)
- Dependency: [D5/S3/Quantum/Analysis/NullConeGravity/NullDiamondSphere4D](NullDiamondSphere4D.md)
