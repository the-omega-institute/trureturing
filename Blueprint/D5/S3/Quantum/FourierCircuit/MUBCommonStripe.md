# Literal stripe transport forces one-sided Born degeneracy

## Abstract

Literal stripe transport forces one-sided Born degeneracy

**Theorem 1.1 (Closed internal Born transport detects reciprocal Heron degeneracy).**

Lean statement: `D5/S3/Quantum/FourierCircuit/MUBCommonStripe.internal_degeneracy_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/MUBCommonStripe.internal_degeneracy_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The common imaginary part of the internal cyclic crossing factors vanishes exactly at the reciprocal Heron boundary. The identity uses actual closure of a complex overlap triple.

**Theorem 1.2 (A real square transport eliminates the twisted-axis phase).**

Lean statement: `D5/S3/Quantum/FourierCircuit/MUBCommonStripe.twisted_squared_pressure`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/MUBCommonStripe.twisted_squared_pressure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Squaring the imaginary-part identity gives an exact relation between the squared imaginary coordinate of the twisted internal factor and both real and imaginary coordinates of the cross factor, without choosing phase representatives.

**Theorem 1.3 (Four observed crossing triples force exactly one internal Heron degeneration).**

Lean statement: `D5/S3/Quantum/FourierCircuit/MUBCommonStripe.four_cross_actual_row_stripe`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/MUBCommonStripe.four_cross_actual_row_stripe` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a nonconstant row stripe with four closed crossings of the same ordered positive Born profile, the literal opposed-loop equations force the straight internal triangle onto the reciprocal Heron boundary and the twisted triangle off it. No premise supplies reciprocal parametrization. The signed loop equations remain hypotheses of the literal shared-phase interface, and the mixed-degeneracy residual and unrestricted dimension-six problem are not decided.

**Theorem 1.4 (A nonconstant row stripe cannot contain a repeated crossing Born slot).**

Lean statement: `D5/S3/Quantum/FourierCircuit/MUBCommonStripe.actual_row_repeated_cross_impossible`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/MUBCommonStripe.actual_row_repeated_cross_impossible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Twisted-axis pressure turns repeated crossing Born values into matching repeated internal Born values. The straight Heron boundary and flatness then force the remaining twisted Born value to be four thirds, contradicting the strict upper bound of one. This endpoint treats repeated crossing slots; the separate scalar elimination handles distinct slots outside Lean.

**Theorem 1.5 (Literal Born and rank data reduce the stripe to two scalar equations).**

Lean statement: `D5/S3/Quantum/FourierCircuit/MUBCommonStripe.actual_row_stripe_normalized`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/MUBCommonStripe.actual_row_stripe_normalized` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The observed crossing triple determines both internal profiles up to one shared normalizer. Straight Heron and the two actual flatness equations eliminate it. Separately, a written exact subresultant and rational interval replay excludes the strict positive profile solutions, including the distinct case; this replay is not a Lean endpoint. The literal opposed readout equations and rank attachment remain hypotheses, and unrestricted dimension six is not settled.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/MUBCommonStripe.actual_row_repeated_cross_impossible`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/MUBCommonStripe.actual_row_stripe_normalized`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/MUBCommonStripe.four_cross_actual_row_stripe`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/MUBCommonStripe.internal_degeneracy_iff`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/MUBCommonStripe.twisted_squared_pressure`
- Dependency: [D5/S3/Quantum/FourierCircuit/BipartiteResidualElimination](BipartiteResidualElimination.md)
