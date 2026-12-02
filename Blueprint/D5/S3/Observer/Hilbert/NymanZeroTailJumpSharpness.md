# Sharp balanced Nyman jumps

## Abstract

A two-scale synthesis and alternating reciprocal cells give lower bounds for the optimal jump constant.

**Theorem 1.1 (Finite balanced syntheses exceed twice their energy and give conditional sharpness).**

Lean statement: `D5/S3/Observer/Hilbert/NymanZeroTailJumpSharpness.zero_tail_jump_energy_optimal`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Hilbert/NymanZeroTailJumpSharpness.zero_tail_jump_energy_optimal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Luis Báez-Duarte (2002). *A strengthening of the Nyman-Beurling criterion for the Riemann Hypothesis*. URL: <https://arxiv.org/abs/math/0202141v2>.

*Commentary.*

For a real constant C below four, suppose C is at most two or the unit-interval indicator belongs to the half-line L2 closure of the natural-dilation span. There are finite complex coefficients of zero reciprocal moment whose complete weighted jump energy exceeds C times their squared synthesis norm.

The coefficients (1, -2) give the unconditional witness for C at most two. Their jump at index j has modulus 1/j. The synthesis is bounded in modulus by one, vanishes past one, and vanishes on the second and fourth reciprocal cells. Its squared norm is at most 47/60. The squared jumps through index thirteen sum to more than 47/30.

The half-line approximation error bounds the reciprocal moment. Subtracting that moment at dilation one places the target in the closure of the balanced span. Positive integer dilation preserves that span, and differences of two dilated targets give reciprocal interval indicators.

Take an alternating block on the cells indexed from M through 2M minus one. Its squared norm is 1/(2M). Its interior jumps alone yield a ratio of at least 4 minus 8/(M+1). The finite Balazard jump readouts are continuous on the half-line Hilbert space, so a strict margin persists on one actual balanced finite synthesis. The complete jump sum dominates these terms.

In the written argument, Báez-Duarte's Theorem 1.1 takes classical RH from the frozen theorem D5/S3/Zeros/GRH.riemannHypothesis and gives the closure premise. The Lean theorem takes that closure premise explicitly.

## References

- Truth anchor: `D5/S3/Observer/Hilbert/NymanZeroTailJumpSharpness.zero_tail_jump_energy_optimal`
- Dependency: [D5/S3/Observer/Hilbert/BalazardReciprocalCells](BalazardReciprocalCells.md)
- Dependency: [D5/S3/Observer/Hilbert/NymanBeurlingConeResidual](NymanBeurlingConeResidual.md)
- Dependency: [D5/S3/Observer/Hilbert/NymanZeroTailJump](NymanZeroTailJump.md)
