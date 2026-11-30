# Sharp balanced Nyman jumps

## Abstract

Alternating reciprocal cells give the sharp jump constant under natural-span approximation.

**Theorem 1.1 (A finite balanced synthesis exceeds every smaller constant).**

Lean statement: `D5/S3/Observer/Hilbert/NymanZeroTailJumpSharpness.zero_tail_jump_energy_optimal`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Hilbert/NymanZeroTailJumpSharpness.zero_tail_jump_energy_optimal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Luis Báez-Duarte (2002). *A strengthening of the Nyman-Beurling criterion for the Riemann Hypothesis*. URL: <https://arxiv.org/abs/math/0202141v2>.

*Commentary.*

Suppose the unit-interval indicator belongs to the half-line L2 closure of the natural-dilation span. For every real C below four, there are finite complex coefficients of zero reciprocal moment whose complete weighted jump energy exceeds C times their squared synthesis norm.

The half-line approximation error bounds the reciprocal moment. Subtracting that moment at dilation one places the target in the closure of the balanced span. Positive integer dilation preserves that span, and differences of two dilated targets give reciprocal interval indicators.

Take an alternating block on the cells indexed from M through 2M minus one. Its squared norm is 1/(2M). Its interior jumps alone yield a ratio of at least 4 minus 8/(M+1). The finite Balazard jump readouts are continuous on the half-line Hilbert space, so a strict margin persists on one actual balanced finite synthesis. The complete jump sum dominates these terms.

Báez-Duarte's Theorem 1.1 supplies the closure premise from classical RH in the literature. The Lean theorem takes that closure premise explicitly.

## References

- Truth anchor: `D5/S3/Observer/Hilbert/NymanZeroTailJumpSharpness.zero_tail_jump_energy_optimal`
- Dependency: [D5/S3/Observer/Hilbert/BalazardReciprocalCells](BalazardReciprocalCells.md)
- Dependency: [D5/S3/Observer/Hilbert/NymanBeurlingConeResidual](NymanBeurlingConeResidual.md)
- Dependency: [D5/S3/Observer/Hilbert/NymanZeroTailJump](NymanZeroTailJump.md)
