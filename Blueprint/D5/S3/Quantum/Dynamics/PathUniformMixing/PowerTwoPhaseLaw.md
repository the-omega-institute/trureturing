# Finite cyclic phase laws for power-of-two paths

## Abstract

Cyclic Fourier orthogonality realizes the stretched path difference moments with positive weights.

**Definition 1.1 (Sample angle).**

Lean statement: `D5/S3/Quantum/Dynamics/PathUniformMixing/PowerTwoPhaseLaw.sampleAngle`

*Formalization.* `D5/S3/Quantum/Dynamics/PathUniformMixing/PowerTwoPhaseLaw.sampleAngle` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a residue x modulo m, use the angle 2π times its canonical natural representative divided by m.

**Definition 1.2 (Phase ramp coefficient).**

Lean statement: `D5/S3/Quantum/Dynamics/PathUniformMixing/PowerTwoPhaseLaw.coefficient`

*Formalization.* `D5/S3/Quantum/Dynamics/PathUniformMixing/PowerTwoPhaseLaw.coefficient` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a zero-based mode index r, the integer slope is floor(q/2) − (r+1).

**Definition 1.3 (Sampled phase ramp).**

Lean statement: `D5/S3/Quantum/Dynamics/PathUniformMixing/PowerTwoPhaseLaw.phase`

*Formalization.* `D5/S3/Quantum/Dynamics/PathUniformMixing/PowerTwoPhaseLaw.phase` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Multiply the integer ramp coefficient by the cyclic sample angle.

**Definition 1.4 (Cyclic Fourier weights).**

Lean statement: `D5/S3/Quantum/Dynamics/PathUniformMixing/PowerTwoPhaseLaw.weight`

*Formalization.* `D5/S3/Quantum/Dynamics/PathUniformMixing/PowerTwoPhaseLaw.weight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

With m positive, assign each residue x the weight [1 − 2c times the sum of cos(2jξ) over 1 ≤ j ≤ g] divided by m, where ξ is the angle of x.

**Theorem 1.5 (Stretched cosine moments at cyclic samples).**

Lean statement: `D5/S3/Quantum/Dynamics/PathUniformMixing/PowerTwoPhaseLaw.power_two_phase_law`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/PowerTwoPhaseLaw.power_two_phase_law` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take q = 2^a with a ≥ 2, N = q−1, g = (N−1)/2 and cyclic sample size m > 2(N−1). For a stretch λ with 1 < λ < N/(N−1), the weights with c = λ/N are positive and sum to one. The middle phase is zero and reflection negates the phase, so reflected complex phases are conjugates.

The density is Kang’s equation (S10). The bound cos ≤ 1 makes the density at least 1 − 2gλ/N > 0, with equality at the zero sample. Uniform averaging on the cyclic roots kills every nontrivial character. Multiplying by the density adds the frequencies ±2j to the mode difference. Since the resulting absolute frequencies are at most 2(N−1) < m, reduction modulo m introduces no aliases. The zero gap has moment one, a nonzero even gap has moment −λ/N, and an odd gap has moment zero. [Kang, Arithmetic of Bohr Frequencies Governs Uniform Mixing, arXiv:2609.14463v1](https://arxiv.org/html/2609.14463v1#Thmtheorem22)

Kang’s ramp gives phase differences with slope s−r. The identities for phase sums and differences give the cosine and sine product moments in S23. The difference readout here is their sum, by the cosine subtraction identity. In S24, Kang mixes the stretched moments with Haar means, uses density and relative interior to attain the target on the time orbit, and bounds the finite support by Carathéodory’s theorem. [Kang, Proposition S23](https://arxiv.org/html/2609.14463v1#Thmtheorem23) · [Kang, Theorem S24](https://arxiv.org/html/2609.14463v1#Thmtheorem24)

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/PowerTwoPhaseLaw.coefficient`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/PowerTwoPhaseLaw.phase`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/PowerTwoPhaseLaw.power_two_phase_law`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/PowerTwoPhaseLaw.sampleAngle`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/PowerTwoPhaseLaw.weight`
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/ProjectorMixing](ProjectorMixing.md)
