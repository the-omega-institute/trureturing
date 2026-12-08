# Exact inclusive circular QPE thresholds

## Abstract

Exact inclusive circular QPE thresholds

**Theorem 1.1 (Circular form of the QPE kernel).**

$$\forall n \in \mathit{Nat},\; \forall theta \in \mathit{Real},\; \forall j \in \operatorname{Fin}\left(2^{n}\right),\; \operatorname{probability}\left(2^{n}, \mathit{theta}, j\right) = \operatorname{ite}\left(\operatorname{circularDistance}\left(2^{n}, \mathit{theta}, j\right) = 0, 1, \frac{\operatorname{sin}\left(\mathit{pi} \cdot \operatorname{foldedOffset}\left(2^{n}, \mathit{theta}\right)\right)}{2^{n} \cdot \operatorname{sin}\left(\mathit{pi} \cdot \operatorname{circularDistance}\left(2^{n}, \mathit{theta}, j\right)\right)}^{2}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QPECircularTailThreshold.probability_circular_kernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For Q = 2^n, write a for the UnitAddCircle norm of Q times the phase and d for the circular distance to the outcome. The probability at d = 0 is one. At d > 0 it is the square of sin(πa) divided by Q sin(πd). The formula follows from the existing inverse Fourier geometric sum and the invariance of absolute sine under integer shifts of its argument in turns.

**Theorem 1.2 (Exactly when the bad event has all the mass).**

$$\forall n \in \mathit{Nat},\; \forall theta \in \mathit{Real},\; \forall epsilon \in \mathit{Real},\; \operatorname{circularTail}\left(n, \mathit{theta}, \mathit{epsilon}\right) = 1 \Leftrightarrow 2^{n} \cdot \mathit{epsilon} \le \operatorname{foldedOffset}\left(2^{n}, \mathit{theta}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QPECircularTailThreshold.circularTail_eq_one_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The least label distance in grid units is a. Lifting any label to its nearest integer representative gives a lower bound of a. Conversely, reducing the nearest integer to Q times the phase modulo Q supplies a label that realizes a. Its probability is positive by the nearest-grid lower bound. Consequently the inclusive bad event has mass one exactly when Qε ≤ a. For 0 < Qε ≤ 1/2, these offsets give all maximizers.

**Theorem 1.3 (Exact inclusive tail for two labels).**

$$\forall theta \in \mathit{Real},\; \forall epsilon \in \mathit{Real},\; \operatorname{circularTail}\left(1, \mathit{theta}, \mathit{epsilon}\right) = \operatorname{ite}\left(2 \cdot \mathit{epsilon} \le \operatorname{foldedOffset}\left(2, \mathit{theta}\right), 1, \operatorname{ite}\left(2 \cdot \mathit{epsilon} \le 1 - \operatorname{foldedOffset}\left(2, \mathit{theta}\right), \operatorname{sin}\left(\mathit{pi} \cdot \frac{\operatorname{foldedOffset}\left(2, \mathit{theta}\right)}{2}\right)^{2}, 0\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QPECircularTailThreshold.circularTail_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For Q = 2 the nearest distance is a/2 and the farther distance is (1 − a)/2. The tail is one when both enter, sin²(πa/2) when only the farther label enters, and zero when neither enters. Both tests include equality.

**Theorem 1.4 (Two-label radius-boundary maximum).**

$$\forall theta \in \mathit{Real},\; \forall epsilon \in \mathit{Real},\; \frac{1}{4} < \mathit{epsilon} \Rightarrow \left(\mathit{epsilon} < \frac{1}{2} \Rightarrow \left(\operatorname{circularTail}\left(1, \mathit{theta}, \mathit{epsilon}\right) \le \operatorname{sin}\left(\mathit{pi} \cdot \left(\frac{1}{2} - \mathit{epsilon}\right)\right)^{2} \land \left(\operatorname{circularTail}\left(1, \mathit{theta}, \mathit{epsilon}\right) = \operatorname{sin}\left(\mathit{pi} \cdot \left(\frac{1}{2} - \mathit{epsilon}\right)\right)^{2} \Leftrightarrow \operatorname{foldedOffset}\left(2, \mathit{theta}\right) = 1 - 2 \cdot \mathit{epsilon}\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QPECircularTailThreshold.circularTail_two_middle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 1/4 < ε < 1/2 the maximum is sin²(π(1/2 − ε)), achieved exactly when a = 1 − 2ε, for example at phase 1/2 − ε. The sine square is strictly increasing over the relevant folded interval up to that boundary. At ε = 1/3, phase 1/3 has mass 1/4 and the grid midpoint phase 1/4 has mass zero.

**Theorem 1.5 (Exact ordering of the even-grid labels).**

Lean statement: `D5/S3/Quantum/QPECircularTailThreshold.evenGrid_fold`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QPECircularTailThreshold.evenGrid_fold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For Q = 2M with M positive, write Qθ as its rounded integer plus a signed offset of absolute value a ≤ 1/2. Arrange the residues in the order 0, +1, −1, …, +(M − 1), −(M − 1), +M. Negate these residues when the offset is negative and add the rounded integer modulo Q. This gives a permutation of the physical labels. Translation preserves the Fourier amplitude and reflection conjugates it. The circle distances in grid units are a, 1 − a, 1 + a, …, M − a. Distinct ranks tie precisely at consecutive ranks, at a = 0 if the earlier rank is odd and a = 1/2 if it is even. Ranks start at zero.

**Theorem 1.6 (Inclusive tail as a fixed-count sum).**

Lean statement: `D5/S3/Quantum/QPECircularTailThreshold.circularTail_eq_evenGridFixedTail`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QPECircularTailThreshold.circularTail_eq_evenGridFixedTail` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For Q = 2^(n + 1), count the ordered distances in grid units that are strictly below Qε. If this count is N, the actual tail is the Fourier mass of all ranks at least N at phase a/Q. The strict test on good ranks includes every distance equal to Qε in the tail.

**Theorem 1.7 (Sine kernel at each retained rank).**

Lean statement: `D5/S3/Quantum/QPECircularTailThreshold.evenGridFixedTail_eq_kernel`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QPECircularTailThreshold.evenGridFixedTail_eq_kernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 ≤ a ≤ 1/2 and any N, sum over ranks at least N. At a retained rank of circular distance d, use weight one if d = 0 and the square of sin(πa) divided by Q sin(πd) otherwise. Here d is the corresponding ordered distance in grid units divided by Q.

The definitions are the single-eigenphase inverse Fourier probability and the inclusive UnitAddCircle event of Quantum Geometry Appendix K.1. The uniform upper estimate in `D5/S3/Quantum/QPECircularTail` uses the same event. Chappell et al., arXiv:1102.0108v2, equations (12)–(20), use a strict failure event and a symmetric integer window, with a midpoint calculation based on a Taylor expansion. The two-label radius-boundary maximum concerns the inclusive circular window.

## References

- Truth anchor: `D5/S3/Quantum/QPECircularTailThreshold.circularTail_eq_evenGridFixedTail`
- Truth anchor: `D5/S3/Quantum/QPECircularTailThreshold.circularTail_eq_one_iff`
- Truth anchor: `D5/S3/Quantum/QPECircularTailThreshold.circularTail_two`
- Truth anchor: `D5/S3/Quantum/QPECircularTailThreshold.circularTail_two_middle`
- Truth anchor: `D5/S3/Quantum/QPECircularTailThreshold.evenGridFixedTail_eq_kernel`
- Truth anchor: `D5/S3/Quantum/QPECircularTailThreshold.evenGrid_fold`
- Truth anchor: `D5/S3/Quantum/QPECircularTailThreshold.probability_circular_kernel`
- Dependency: [D5/S3/Quantum/QPECircularTail](QPECircularTail.md)
- Dependency: [D5/S3/Quantum/ShorCountingMarginal](ShorCountingMarginal.md)
- Narrative reference: [D5/S3/Quantum/QPECircularTail](QPECircularTail.md)
