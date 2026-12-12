# Sharp ambient floor of a supported probe

## Abstract

The supported inverse-root norm gives the largest ambient operator floor of a positive probe.

**Theorem 1.1 (Largest supported floor).**

$$\operatorname{max} \{\lambda \in \mathbb{R} | 0 \leq \lambda \land \lambda P \leq X\} = \frac{1}{\Vert W P W\Vert}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Instruments/JointSectorFloor.greatest_supported_floor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let X and P be positive semidefinite matrices on the same finite complex matrix space, with P nonzero. Let S project onto the support of X and assume SP = PS = P. Write W for the spectral inverse square root of X, extended by zero on its kernel. The norm is the operator norm and the inequality uses Loewner order.

Congruence by W sends X to S. Conversely, congruence by the positive square root of X recovers P from WPW and sends the identity to X. For a nonnegative candidate floor, the resulting inequality against the identity is equivalent to a bound on the norm of the positive matrix WPW. The support assumption and P nonzero ensure that this norm is positive.

In detector calibration, X is the full unnormalized accepted input and P can be a sector projection. This gives an ambient floor even when X couples the sector to its complement.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Instruments/JointSectorFloor.greatest_supported_floor`
- Dependency: [D5/S3/Quantum/Lieb/PositiveMapJensen](../../Lieb/PositiveMapJensen.md)
- Dependency: [D5/S3/Quantum/Lieb/SupportPerspectiveTransformer](../../Lieb/SupportPerspectiveTransformer.md)
