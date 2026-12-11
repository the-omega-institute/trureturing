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

$$\begin{aligned}a, m \in \mathbb{N},\quad \lambda \in \mathbb{R},\quad q = 2^{a},\quad N = q - 1\\2 \leq a \land 0 < m \land 2(N - 1) < m \land 1 < \lambda < \frac{N}{N - 1}\\\operatorname{w}\left(x\right) = \operatorname{weight}\left(\left\lfloor\frac{N - 1}{2}\right\rfloor, \frac{\lambda}{N}, x\right)\quad (x \in \operatorname{ZMod}\left(m\right))\\\longrightarrow (\forall x \in \operatorname{ZMod}\left(m\right), \operatorname{w}\left(x\right) > 0) \land \sum_{x \in \operatorname{ZMod}\left(m\right)} \operatorname{w}\left(x\right) = 1\\\quad \land (\forall x \in \operatorname{ZMod}\left(m\right), r \in \operatorname{Fin}\left(N\right), \operatorname{val}\left(r\right) + 1 = \frac{q}{2} \implies \left(\theta_{x}\right)\left(r\right) = 0)\\\quad \land (\forall x \in \operatorname{ZMod}\left(m\right), r \in \operatorname{Fin}\left(N\right), \left(\theta_{x}\right)\left(\operatorname{rev}\left(r\right)\right) = -\left(\theta_{x}\right)\left(r\right))\\\quad \land (\forall x \in \operatorname{ZMod}\left(m\right), r \in \operatorname{Fin}\left(N\right), \exp(i \left(\theta_{x}\right)\left(\operatorname{rev}\left(r\right)\right)) = \overline{\exp(i \left(\theta_{x}\right)\left(r\right))})\\\quad \land (\forall r, s \in \operatorname{Fin}\left(N\right), \sum_{x \in \operatorname{ZMod}\left(m\right)} \operatorname{w}\left(x\right) \operatorname{cos}\left(\left(\theta_{x}\right)\left(r\right) - \left(\theta_{x}\right)\left(s\right)\right) = \begin{cases}1&r = s\\\lambda \left(T_{N}\right)\left(r, s\right)&r \neq s\end{cases})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/PowerTwoPhaseLaw.power_two_phase_law` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take q = 2^a with a ≥ 2, N = q−1, g = (N−1)/2 and cyclic sample size m > 2(N−1). The stretch λ lies strictly between one and N/(N−1). The weight is the cyclic Fourier weight with c = λ/N. The symbol θₓ(r) denotes phase(q, x, r) and the bar on a complex exponential denotes complex conjugation. The indices r and s are zero-based. A mode with index r has one-based label r+1, and its reflection has index N−1−r. The target T_N is one on the diagonal, minus 1/N for distinct indices of the same parity, and zero for opposite parities.

The density is Kang’s equation (S10). The bound cos ≤ 1 makes the density at least 1 − 2gλ/N > 0, with equality at the zero sample. Uniform averaging on the cyclic roots kills every nontrivial character. The required frequencies are the integer mode difference d and the shifts d ± 2j for 1 ≤ j ≤ g. Each has absolute value at most 2(N−1) < m, so its residue modulo m is zero exactly when the integer frequency is zero. The unshifted frequency contributes at d = 0. A nonzero even d gives exactly one zero shifted frequency, and an odd d gives none. The zero gap has moment one, a nonzero even gap has moment −λ/N, and an odd gap has moment zero. [Kang, Arithmetic of Bohr Frequencies Governs Uniform Mixing, arXiv:2609.14463v1](https://arxiv.org/html/2609.14463v1#Thmtheorem22)

Kang’s ramp gives phase differences with slope s−r. The identities for phase sums and differences give the cosine and sine product moments in S23. The difference readout here is their sum, by the cosine subtraction identity. In S24, Kang mixes the stretched moments with Haar means, uses density and relative interior to attain the target on the time orbit, and bounds the finite support by Carathéodory’s theorem. [Kang, Proposition S23](https://arxiv.org/html/2609.14463v1#Thmtheorem23) · [Kang, Theorem S24](https://arxiv.org/html/2609.14463v1#Thmtheorem24)

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/PowerTwoPhaseLaw.coefficient`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/PowerTwoPhaseLaw.phase`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/PowerTwoPhaseLaw.power_two_phase_law`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/PowerTwoPhaseLaw.sampleAngle`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/PowerTwoPhaseLaw.weight`
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/ProjectorMixing](ProjectorMixing.md)
