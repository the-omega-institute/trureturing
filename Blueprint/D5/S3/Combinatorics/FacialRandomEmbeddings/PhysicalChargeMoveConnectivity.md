# Literal fixed-excess local charge-move graph

## Abstract

PhysicalChargeMoveConnectivity

**Theorem 1.1 (Actual two-site charge-move components are exactly the excess-five count slices).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalChargeMoveConnectivity.actual_pair_components`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalChargeMoveConnectivity.actual_pair_components` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The local move is an actual pair of literal category words of the same charge with available input counts and exact four-coordinate transport. Every such move preserves the excess-five count, by the explicit finite charge alphabet. Conversely the 1+1 to 0+2 move connects every feasible two-count interval at fixed five-count, using the protected actual reverse histogram.

**Theorem 1.2 (Actual feasible physical histogram is connected by two- and three-site equal-charge replacements).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalChargeMoveConnectivity.actual_two_three_connected`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalChargeMoveConnectivity.actual_two_three_connected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose maximal excess-two count in the current feasible slice; a higher feasible five-count permits the literal triple 2+2+1 to 5+0+0 or 2+2+2 to 5+1+0 according to residual parity. These exact moves connect all feasible histogram profiles for every n and excess, not only interior density. Actual raw flag permutations and the quantum reduced-density support/uniqueness, spectral or recovery statements are separate written arguments; no native operator reconstruction is claimed.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalChargeMoveConnectivity.actual_pair_components`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalChargeMoveConnectivity.actual_two_three_connected`
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/ReversePhysicalMarkShift](ReversePhysicalMarkShift.md)
