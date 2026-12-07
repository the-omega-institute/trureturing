# The pressure cutoff and its maximal growth rate

## Abstract

The limiting pressure-resonance cubic has an attained maximal real part.

**Theorem 1.1 (An exact maximum among the complex roots).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/PressureResonanceGrowth.growth_max`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/PressureResonanceGrowth.growth_max` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The pressure parameter p is nonnegative and the feedback coefficient k is positive. The cubic is z cubed plus p times z minus i times k. The intermediate value theorem supplies a positive t with t squared exceeding p and t cubed minus p times t equal to k.

The root minus i times t gives a linear factor. Completing the square on the remaining quadratic gives the upper envelope of the real parts. The envelope is half the real square root of three times t squared minus four times p. When that argument is negative the real square root is zero, and the linear factor supplies a root with real part zero.

The envelope is positive exactly when four times p cubed is less than twenty-seven times k squared. The proof provides an attaining root at every allowed pair of parameters. In the frozen pressure model, this cubic describes the leading scaled frequency offsets.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/PressureResonanceGrowth.growth_max`
