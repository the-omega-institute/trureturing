# Dilating a fixed finite gap shape

## Abstract

Dilating a fixed finite gap shape

**Theorem 1.1 (Uniform comparison of integrated remainders under gap dilation).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanMovingRadius.higherRemainderMass_dilate_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanMovingRadius.higherRemainderMass_dilate_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a positive depth parameter a, a finite nonempty real gap vector p, and a positive dilation c. At every order k, the integrated remainder at cp lies between min(c, 1/c) and max(c, 1/c) times (c²)ᵏ times the integrated remainder at p. This includes order zero and vectors with zero coordinates.

Scaling all squared gap rates by c² and the integration variable by c multiplies the gap remainder by (c²)ᵏ. The positive depth remainder decreases in its argument s while its product with s increases. The adjacent depth identity gives the latter monotonicity from the former. Combining these comparisons under the integral and including the factor c from the change of variables gives the two bounds.

**Theorem 1.2 (The normalized critical limit for dilations tending to one).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanMovingRadius.higherRemainderMass_moving_critical_limit`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanMovingRadius.higherRemainderMass_moving_critical_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Start from a critical gap vector with maximal depth and squared-gap rates b and v satisfying bv = 1. Write d+1 and g+1 for their multiplicities. For any sequence of positive dilations cₖ tending to one, the integrated remainder at cₖp divided by (cₖ²)ᵏ k^(d+g) tends to the fixed critical constant a^(−m)b^L P_D P_G/(√b d! g!).

The uniform dilation comparison bounds the normalized remainder between two multiples of the fixed-shape normalized remainder. Both comparison factors tend to one. The dilations preserve the relative gap coordinates and the multiplicities of tied rates.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanMovingRadius.higherRemainderMass_dilate_bounds`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanMovingRadius.higherRemainderMass_moving_critical_limit`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanCriticalPairing](NymanCriticalPairing.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteGapMovingDepth](NymanFiniteGapMovingDepth.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanHigherGapCorrections](NymanHigherGapCorrections.md)
