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

The definitions are the single-eigenphase inverse Fourier probability and the inclusive UnitAddCircle event of Quantum Geometry Appendix K.1. The uniform upper estimate in `D5/S3/Quantum/QPECircularTail` uses the same event. Chappell et al., arXiv:1102.0108v2, equations (12)–(20), use a strict failure event and a symmetric integer window, with a midpoint calculation based on a Taylor expansion. The two-label radius-boundary maximum concerns the inclusive circular window.

## References

- Truth anchor: `D5/S3/Quantum/QPECircularTailThreshold.circularTail_eq_one_iff`
- Truth anchor: `D5/S3/Quantum/QPECircularTailThreshold.circularTail_two`
- Truth anchor: `D5/S3/Quantum/QPECircularTailThreshold.circularTail_two_middle`
- Truth anchor: `D5/S3/Quantum/QPECircularTailThreshold.probability_circular_kernel`
- Dependency: [D5/S3/Quantum/QPECircularTail](QPECircularTail.md)
- Dependency: [D5/S3/Quantum/ShorCountingMarginal](ShorCountingMarginal.md)
- Narrative reference: [D5/S3/Quantum/QPECircularTail](QPECircularTail.md)
