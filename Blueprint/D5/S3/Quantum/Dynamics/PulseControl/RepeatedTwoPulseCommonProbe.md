# Common optimal probes

## Abstract

Common optimal pure probes for repeated orders of two pulses.

**Theorem 1.1 (Horizons one and two certify every horizon).**

$$(\forall n, O(n, x)) \iff (O(1, x) \land O(2, x)) \iff ((ad) \cdot x=0 \land h \cdot x=0)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PulseControl/RepeatedTwoPulseCommonProbe.common_probe_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let the pulse products be P = BA and Q = AB, with common real part a and imaginary parts p and q. For a pure unit probe x, O(n, x) means optimality at n. Set d = q − p and h = Im(pq). The shared scalar recurrence starts at (1, 0) and sends (c, s) to (ac − (1 − a²)s, c + as). The existing sharp-chord criterion applies to the normal wₙ = cₙsₙd − sₙ²h. The identities w₁ = ad − h and w₂ − 4a²w₁ = −2ad recover both constraints. When a vanishes the recurrence gives cₙsₙ = 0 for every horizon.

**Theorem 1.2 (Sphere, great circle, or opposite pair).**

$$C \neq \emptyset, C \in \{\mathbb{S}^{2}, G(w_{1}), \{z, -z\}\}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PulseControl/RepeatedTwoPulseCommonProbe.common_probe_classification` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write C for the common equality set, G(w₁) for the great circle perpendicular to w₁, and z for the normalized p + q when nonzero. Equal imaginary norms give d perpendicular to p + q. When both a and h are nonzero, the vector triple product makes the cross product of h and d a nonzero multiple of p + q, yielding its two normalized directions. If p = q, or if a = 0 and p = −q, the entire sphere qualifies. The remaining case, with a = 0 or h = 0, has a nonzero first normal and its perpendicular great circle. Each case has attaining probes and requires zero, one, or two tests respectively.

**Theorem 1.3 (Which chosen horizon pairs certify optimality).**

$$\begin{aligned}m \leq n,\quad a \neq 0,\quad h \neq 0\\Cert(m, n) \iff \operatorname{Im}(P^{m}) \neq 0 \land \operatorname{Im}(P^{n}) \neq 0 \land \operatorname{Im}(P^{n-m}) \neq 0\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PulseControl/RepeatedTwoPulseCommonProbe.pair_certifies_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For natural horizons, Cert(m, n) means these tests imply all-horizon optimality for any pure unit probe. In the rank-two case, order the normal coefficients by the columns d and h. The determinant is −sₘsₙsₙ₋ₘ. A nonzero determinant recovers both orthogonality constraints. If it vanishes, one of the two tests implies the other and single-horizon minimality gives a counterexample to certification. The three factors are nonzero precisely when the corresponding powers of P have nonzero imaginary parts.

**Theorem 1.4 (Equality sets when two horizon tests are dependent).**

$$\begin{aligned}m \leq n,\quad h \neq 0\\\forall k, w_{k} = 0 \iff \operatorname{Im}(P^{k}) = 0\\\operatorname{Im}(P^{m}) = 0 \land \operatorname{Im}(P^{n}) = 0\quad \implies \quad C = \mathbb{S}^{2}\\\operatorname{Im}(P^{n}) = 0\quad \implies \quad C = G(w_{m})\\\operatorname{Im}(P^{m}) = 0\quad \implies \quad C = G(w_{n})\\\operatorname{Im}(P^{n-m}) = 0\quad \implies \quad w_{n} = w_{m},\quad C = G(w_{m})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PulseControl/RepeatedTwoPulseCommonProbe.singular_pair_probes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here h = Im(pq), C is the set of pure unit probes optimal at m and n, and G(w) consists of all pure unit vectors perpendicular to w. For a nonzero normal this is a great circle. The cross component of the normal has the negative square of the imaginary coefficient. It detects inactivity because p × q is nonzero and perpendicular to q − p. This nonparallel condition is needed. Opposite imaginary directions can give a scalar relative lift even when the individual powers still have imaginary parts. When the separation power is real, the coefficient addition law multiplies both coefficients by the same sign. The natural subtraction n − m denotes this separation because m ≤ n.

**Theorem 1.5 (Only horizons one and two certify every pulse pair).**

$$\begin{aligned}m < n\\Universal(m, n) \iff m = 1 \land n = 2\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PulseControl/RepeatedTwoPulseCommonProbe.universally_certifying_pair_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Universal(m, n) means certification for all choices of pulses, with m < n. For a candidate with largest horizon N ≥ 3, set a = cos(π/N). Choose two orthogonal pure unit axes and the same half-angle for both pulses, with cosine √a and sine √(1 − a). The products have scalar part a and a nonzero cross product of their imaginary parts. The imaginary part of the Nth power vanishes, so the chosen pair fails the determinant criterion. A pair containing zero fails the same criterion on any rank-two instance.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/PulseControl/RepeatedTwoPulseCommonProbe.common_probe_classification`
- Truth anchor: `D5/S3/Quantum/Dynamics/PulseControl/RepeatedTwoPulseCommonProbe.common_probe_iff`
- Truth anchor: `D5/S3/Quantum/Dynamics/PulseControl/RepeatedTwoPulseCommonProbe.pair_certifies_iff`
- Truth anchor: `D5/S3/Quantum/Dynamics/PulseControl/RepeatedTwoPulseCommonProbe.singular_pair_probes`
- Truth anchor: `D5/S3/Quantum/Dynamics/PulseControl/RepeatedTwoPulseCommonProbe.universally_certifying_pair_iff`
- Dependency: [D5/S3/Quantum/Dynamics/PulseControl/RepeatedTwoPulseOrder](RepeatedTwoPulseOrder.md)
