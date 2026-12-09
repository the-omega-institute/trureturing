# Covariance energy beyond the leading modes

## Abstract

Bilinear product zeros force covariance energy past the sixth and seventh eigenvalues.

**Theorem 1.1 (Bounds for six and seven leading eigenvalues).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveTailSpectrum.five_by_five_tail_prefix_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveTailSpectrum.five_by_five_tail_prefix_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let the outputs of a finite real five-by-five norm composition have dimension at least seven. Its raw output covariance has trace 25. The sum of its six largest eigenvalues is at most 22, and the sum of its seven largest eigenvalues is at most 23.

Project the composition to the leading output eigenspaces. The real bilinear zero theorems in dimensions (3, 5, 6) and (4, 5, 7) yield three and two unit product inputs, respectively, that are killed by these projections. Their first factors can be chosen orthonormally by successive restriction to orthogonal complements. Bessel's inequality puts one unit of trace in the covariance tail for each of these product inputs.

## References

- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveTailSpectrum.five_by_five_tail_prefix_bounds`
- Dependency: [D5/S3/Quantum/Foundation/FlatRealCompositionGram](../../Foundation/FlatRealCompositionGram.md)
- Dependency: [D5/S3/Topology/Antipodal/HopfStiefelLowDimensions](../../../Topology/Antipodal/HopfStiefelLowDimensions.md)
