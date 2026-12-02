# Extremal conditional low-bit gaps in Shor order finding

## Abstract

The extreme conditional low-bit gaps of the modular-input Shor circuit

Run the modular operator on the computational basis state at label one. Let r be the multiplicative order of the base, and let Q be two to the sum of the retained width b and the discarded width t. The low bits specify a residue s below two to the power b. At a target orbit point, the conditional probability for s is the joint probability summed over all counting labels with residue s, divided by the probability of that target orbit point.

**Theorem 1.1 (Maximum absolute gap and its equality residues).**

$$\forall c \in \mathit{Parameters},\; \forall b \in \mathit{Nat},\; \forall t \in \mathit{Nat},\; \forall s \in \operatorname{Fin}\left(2^{b}\right),\; \forall a \in \operatorname{Fin}\left(\operatorname{period}\left(c\right)\right),\; \forall z \in \operatorname{Fin}\left(\operatorname{period}\left(c\right)\right),\; \left(0 < \operatorname{div}\left(2^{b + t}, \operatorname{period}\left(c\right)\right) \land \left(\operatorname{val}\left(a\right) < \operatorname{mod}\left(2^{b + t}, \operatorname{period}\left(c\right)\right) \land \operatorname{mod}\left(2^{b + t}, \operatorname{period}\left(c\right)\right) \le \operatorname{val}\left(z\right)\right)\right) \Rightarrow \left(\left|\operatorname{gap}\left(c, b, t, s, a, z\right)\right| \le \operatorname{gap}\left(c, b, t, 0, a, z\right) \land \left(\left|\operatorname{gap}\left(c, b, t, s, a, z\right)\right| = \operatorname{gap}\left(c, b, t, 0, a, z\right) \Leftrightarrow \left(\operatorname{div}\left(\operatorname{div}\left(2^{b + t}, \operatorname{period}\left(c\right)\right), \operatorname{div}\left(2^{t}, \operatorname{gcd}\left(2^{t}, \operatorname{period}\left(c\right)\right)\right)\right) = 0 \lor \left(\operatorname{mod}\left(s, \operatorname{div}\left(2^{b}, \operatorname{gcd}\left(2^{b}, \operatorname{div}\left(\operatorname{period}\left(c\right), \operatorname{gcd}\left(2^{t}, \operatorname{period}\left(c\right)\right)\right)\right)\right)\right) = 0 \lor \left(\operatorname{div}\left(\operatorname{div}\left(2^{b + t}, \operatorname{period}\left(c\right)\right), \operatorname{div}\left(2^{t}, \operatorname{gcd}\left(2^{t}, \operatorname{period}\left(c\right)\right)\right)\right) = 1 \land \operatorname{mod}\left(s, \operatorname{div}\left(2^{b}, \operatorname{gcd}\left(2^{b}, \operatorname{div}\left(\operatorname{period}\left(c\right), \operatorname{gcd}\left(2^{t}, \operatorname{period}\left(c\right)\right)\right)\right)\right)\right) = \operatorname{div}\left(\operatorname{div}\left(2^{b}, \operatorname{gcd}\left(2^{b}, \operatorname{div}\left(\operatorname{period}\left(c\right), \operatorname{gcd}\left(2^{t}, \operatorname{period}\left(c\right)\right)\right)\right)\right), 2\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/ShorLowBitsFiberTies.shor_lowBits_adjacentFiber_absoluteTie` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* aicyberg (2026). *Finite-register phase estimation and spectral Shor order finding*. URL: <https://github.com/solanaqubits/leanbook/tree/9b742770a2a5dbcf30cf9abc44e711194e957a00>.

*Commentary.*

Take m as the quotient of Q by r. The theorem assumes m is positive. An orbit index a below the remainder of Q modulo r has m plus one input labels, and an orbit index z at or above the remainder has m. Both indices lie in Fin r. The gap is the conditional probability for the first orbit point minus that for the second.

Write h for two to the power t and g for the greatest common divisor of h and r. The first possible surviving positive lag is d equal to h divided by g, and N equal to m divided by d is the number of surviving harmonics. The reduced denominator D is two to the power b divided by its greatest common divisor with r divided by g. The divisions defining m, d, N and D are natural-number divisions.

The actual controlled powers place the input on the orbit at the counting label modulo r. For a fixed target orbit point the inverse Fourier transform acts on that arithmetic progression. Its normalization follows from inverse Fourier norm preservation, giving target probability equal to the progression length divided by Q.

Summing over the discarded bits cancels every lag except multiples of d. Subtracting the two normalized progression powers leaves a cosine sum with positive coefficients. Its absolute value is at most its value at zero. All gaps vanish when the sum is empty. For a nonempty sum, equality forces every surviving cosine to have one common extreme sign. At negative equality the first cosine is minus one and the second harmonic would give plus one, so negative equality requires exactly one harmonic. Full turns give residue zero modulo D. With an even reduced denominator, the half turn gives residue D divided by two modulo D.

## References

- Truth anchor: `D5/S3/Quantum/ShorLowBitsFiberTies.shor_lowBits_adjacentFiber_absoluteTie`
- Dependency: [D5/S3/Quantum/ShorCountingMarginal](ShorCountingMarginal.md)
