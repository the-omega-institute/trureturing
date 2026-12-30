# How the uniform cutoff depends on axis count

## Abstract

A uniform odd-radius cutoff on one more bilateral axis also works on the original axes.

**Theorem 1.1 (A valid cutoff descends by one axis).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/AxisCountCutoff.physical_cutoff_of_succ`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/AxisCountCutoff.physical_cutoff_of_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let the axis count and cutoff be natural numbers. If the cutoff works uniformly with one more bilateral axis, it also works at the original axis count. Both cutoff conditions use reachable exact covers, a complete row listing with one varying membership pattern, and at most two changes in every other pattern. The odd-radius comparison uses each radius's own least attainable tick, when both ticks exist.

In the finite-window test, add a zero-weight axis absent from every cover row. The old quota, the row count, and all old membership patterns are preserved. The new axis belongs to the constant absent pattern. That pattern may already occur among the old axes.

The real score and the parity-grid score can both be tested with labels on individual axes. The new axis contributes its label with a minus sign in every row. At its smallest admissible label, the radius modulo two, it decreases both optima by the same amount. Dropping its label from any larger-dimensional assignment gives the reverse bound. The floor gaps agree at every radius. The finite-window criterion then transfers the comparison to the smaller axis count.

This lets a failed cutoff in any dimension give a lower bound in every larger dimension. The larger dimensions still require their own upper bounds.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/AxisCountCutoff.physical_cutoff_of_succ`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/FiniteOddRadiusOnset](FiniteOddRadiusOnset.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/OneExceptionOptima](OneExceptionOptima.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/RealAxisScores](RealAxisScores.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/MembershipParityFill](../MembershipParityFill.md)
