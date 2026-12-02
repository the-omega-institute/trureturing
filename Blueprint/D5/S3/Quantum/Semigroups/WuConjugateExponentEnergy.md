# Conjugate exponents for paired Gibbs jumps

## Abstract

Conjugate-exponent invariance of the physical modular-jump generator trace.

**Definition 1.1 (Observable at fixed powered density).**

Lean statement: `D5/S3/Quantum/Semigroups/WuConjugateExponentEnergy.gibbsObservable`

*Formalization.* `D5/S3/Quantum/Semigroups/WuConjugateExponentEnergy.gibbsObservable` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

For finite complex square matrices D and ρ, the observable at exponent s is D^(−1/(2s)) ρ^(1/s) D^(−1/(2s)).

**Theorem 1.2 (Recovery of the powered density).**

Lean statement: `D5/S3/Quantum/Semigroups/WuConjugateExponentEnergy.gibbsObservable_poweredDensity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuConjugateExponentEnergy.gibbsObservable_poweredDensity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

For positive definite D, positive semidefinite ρ and real s > 0, the s-th power of the Gibbs sandwich of this observable by D^(1/(2s)) is ρ. The identity holds for singular ρ.

**Definition 1.3 (Embedded generator trace).**

Lean statement: `D5/S3/Quantum/Semigroups/WuConjugateExponentEnergy.observableTrace`

*Formalization.* `D5/S3/Quantum/Semigroups/WuConjugateExponentEnergy.observableTrace` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

For an observable X at exponent s, write G = D^(1/(2s)). The trace is Re Tr((GXG)^(s−1) G L(X) G), where L is the sum of paired dissipators with rates 2aₖ and 2bₖ for Jₖ and its adjoint.

**Definition 1.4 (Trace at fixed powered density).**

Lean statement: `D5/S3/Quantum/Semigroups/WuConjugateExponentEnergy.generatorTrace`

*Formalization.* `D5/S3/Quantum/Semigroups/WuConjugateExponentEnergy.generatorTrace` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

Evaluate the embedded trace at D^(−1/(2s)) ρ^(1/s) D^(−1/(2s)).

**Theorem 1.5 (Physical trace at conjugate exponents).**

Lean statement: `D5/S3/Quantum/Semigroups/WuConjugateExponentEnergy.generatorTrace_eq_conjugate`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuConjugateExponentEnergy.generatorTrace_eq_conjugate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

Let D be positive definite and ρ positive semidefinite. For a finite family of jumps Jₖ, assume positive rates aₖ and bₖ and D Jₖ D⁻¹ = (aₖ/bₖ) Jₖ. For every real s > 1 the embedded generator traces at s and s/(s−1) agree with the same D, ρ, jumps and rates. Both traces use the eigenframe of ρ in generatorTrace_eq_cosh. Conjugation of s reverses the sign of 2/s−1 and leaves the cosh kernel and the support crossings unchanged. This proves the trace equality underlying the energy clause of the companion theory, Theorem 28.1.

**Definition 1.6 (Physical energy normalization).**

Lean statement: `D5/S3/Quantum/Semigroups/WuConjugateExponentEnergy.generatorEnergy`

*Formalization.* `D5/S3/Quantum/Semigroups/WuConjugateExponentEnergy.generatorEnergy` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

The generator energy is ss′/4 times the embedded trace, with s′ = s/(s−1).

**Theorem 1.7 (Physical energy at conjugate exponents).**

Lean statement: `D5/S3/Quantum/Semigroups/WuConjugateExponentEnergy.generatorEnergy_eq_conjugate`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuConjugateExponentEnergy.generatorEnergy_eq_conjugate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

Under the hypotheses of the trace identity, the physical energies at s and s′ agree because the trace and the factor ss′/4 are invariant.

**Theorem 1.8 (Unique positive observable at the conjugate exponent).**

Lean statement: `D5/S3/Quantum/Semigroups/WuConjugateExponentEnergy.existsUnique_conjugateObservable`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuConjugateExponentEnergy.existsUnique_conjugateObservable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

For any positive semidefinite input X and the same D, jumps, rates and s > 1 as in the trace identity, put M = D^(1/(2s)) X D^(1/(2s)) and ρ = M^s. There is a unique positive semidefinite observable Y at exponent s′ = s/(s−1) with powered Gibbs density ρ and the same physical trace and normalized energy as X. Its formula is D^(−1/(2s′)) ρ^(1/s′) D^(−1/(2s′)), the dual observable of Theorem 28.1 since ρ^(1/s′) = M^(s−1). Uniqueness follows by taking the positive 1/s′ power of the powered density and undoing the Gibbs sandwich. The result applies in particular at 3 and 3/2.

## References

- Truth anchor: `D5/S3/Quantum/Semigroups/WuConjugateExponentEnergy.existsUnique_conjugateObservable`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuConjugateExponentEnergy.generatorEnergy`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuConjugateExponentEnergy.generatorEnergy_eq_conjugate`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuConjugateExponentEnergy.generatorTrace`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuConjugateExponentEnergy.generatorTrace_eq_conjugate`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuConjugateExponentEnergy.gibbsObservable`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuConjugateExponentEnergy.gibbsObservable_poweredDensity`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuConjugateExponentEnergy.observableTrace`
- Dependency: [D5/S3/Quantum/Semigroups/WuModularEdgeSpectral](WuModularEdgeSpectral.md)
