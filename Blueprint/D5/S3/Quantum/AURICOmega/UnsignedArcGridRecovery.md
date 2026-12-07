# Recovering an arc grid from two unsigned comparisons

## Abstract

An outer comparison and a coherent relative comparison determine positions on an ordered arc grid.

**Theorem 1.1 (Two unsigned differences fix an unordered endpoint pair).**

Lean statement: `D5/S3/Quantum/AURICOmega/UnsignedArcGridRecovery.endpoints_eq_or_swap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/UnsignedArcGridRecovery.endpoints_eq_or_swap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Work on a real convex domain with a strictly increasing and strictly convex primitive. For an interval of positive length, the unsigned coordinate difference gives its length. The unsigned primitive difference gives its secant numerator. Strict convexity increases this numerator as an interval of fixed length moves right, so the observations recover its sorted endpoints.

**Theorem 1.2 (A nonrepeating initial triple orders all recovered pairs).**

Lean statement: `D5/S3/Quantum/AURICOmega/UnsignedArcGridRecovery.grid_eq_of_comparisons`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/UnsignedArcGridRecovery.grid_eq_of_comparisons` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume at least two consecutive intervals, each with distinct endpoints, and assume that the first and third positions differ. The first two recovered endpoint sets share exactly the second position. This orders the first pair and determines the position at each later vertex by propagation. In the zero–π S comparison the primitive is the integral of the positive relative connection coefficient, once the outer and coherent relative measurements have been calibrated as unsigned angle lengths.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/UnsignedArcGridRecovery.endpoints_eq_or_swap`
- Truth anchor: `D5/S3/Quantum/AURICOmega/UnsignedArcGridRecovery.grid_eq_of_comparisons`
