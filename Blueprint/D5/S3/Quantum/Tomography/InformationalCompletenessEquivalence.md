# Informational Completeness Equivalence

## Abstract

Centered quantum readout completeness has four equivalent real-linear forms.

**Theorem 1.1 (Quantum informational completeness has four equivalent forms).**

$$\forall d\in \mathbb{N}, \operatorname{NeZero}\left(d\right), A: \operatorname{Type},\\{}E: A \to \operatorname{Herm}_{d}^{0},\\{}V_{0} = \operatorname{span}\left(\mathbb{R}, (E_{i}: i\in A)\right), V = \mathbb{R}I + V_{0},\\{}N = V^{\perp},\\{}\operatorname{Injective}\left((\rho: \operatorname{DensityState}\left(\operatorname{Fin}\left(d\right)\right) \mapsto (i: A \mapsto \Re \operatorname{Tr}\left(\operatorname{matrix}\left(\rho\right) E_{i}\right)))\right) \iff N = \{0\} \iff V = \operatorname{Herm}_{d} \iff\\{}V_{0} = \operatorname{Herm}_{d}^{0}.$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Tomography/InformationalCompletenessEquivalence.informational_completeness_four_way` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each E_i is a real traceless Hermitian effect direction. Its span is the centered visible space. The full visible space is constructed as the scalar identity line plus the embedded centered span, and the invisible residual is its Hilbert-Schmidt orthogonal complement.

The observer signature records the real trace expectation of every centered effect on each positive trace-one density state. Explicit perturbations about the maximally mixed state identify its injectivity with full centered span; finite-dimensional orthogonal decomposition identifies zero residual with full visibility.

## Gaussian crosstalk and shadow visibility

In multiphoton shadow tomography the ideal frame eigenvalue on each adjoint-tower sector is multiplied by the expected normalized character of a Gaussian unitary crosstalk kick. The first nontrivial sector has a strictly positive multiplier for two or more modes at every real noise strength. Thus a visible adjoint sector remains identifiable, with the inverse on that sector amplified by the reciprocal of its multiplier.

A Laguerre comparison gives the adjoint multiplier the lower bound 1/(20(M²−1)). For three modes every sector has a strictly positive multiplier at every real noise strength. An exact finite check through rank 25 meets uniform analytic bounds for all larger ranks. The Library proof gives the rational certificates and the bounds in the three noise regimes.

At fixed nonzero noise, the high-rank multiplier decays as a positive constant times rank to the power 1−M. The constant is proportional to the periodized GUE eigenvalue-difference density at zero. For each mode count, sufficiently high ranks are positive uniformly over noise strengths bounded away from zero.

In three modes, when the squared noise strength is c/(k+1) with c positive, the multiplier decays exponentially as the rank k increases. The logarithmic growth rate of the inverse amplification per rank is the smaller of c and π²/c. The Library proof gives the two leading contributions across this transition.

For every fixed mode count M of at least three, write the squared noise strength as c/(k+(M−1)/2). In the large-rank limit the multiplier is positive throughout each closed interval of c below π and each closed interval above π times the square root of twice the integer part of M²/4 divided by M. For positive c in the first range the inverse amplification has logarithmic rate c per rank. In the second range its rate is π²/c.

## References

- Truth anchor: `D5/S3/Quantum/Tomography/InformationalCompletenessEquivalence.informational_completeness_four_way`
- Dependency: [D5/S3/Quantum/Divergence/QuantumRelativeEntropyDefectComposition](../Divergence/QuantumRelativeEntropyDefectComposition.md)
- Dependency: [D5/S3/Quantum/Entanglement/BipartiteSectorDecomposition](../Entanglement/BipartiteSectorDecomposition.md)
