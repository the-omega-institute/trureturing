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

**Theorem 1.2 (An improved bound for the sixth eigenvalue prefix).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveTailSpectrum.raw_flat_five_by_five_prefix_six_improved`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveTailSpectrum.raw_flat_five_by_five_prefix_six_improved` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let a real positive semidefinite Gram on two five-dimensional factors give identity quadratic values on every real product. The sum of the six largest raw eigenvalues is at most 12 plus four times the square root of six, strictly below 22.

Three orthonormal product inputs have no leading-six component. A signed combination of dual vectors finds a three-dimensional local subspace where the bilinear zero theorem supplies a fourth product input. Its squared projection onto the first three is at most one third. Bounding the tail on the orthogonal residual yields the sharper estimate.

**Theorem 1.3 (A gap in the seventh eigenvalue prefix).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveTailSpectrum.raw_flat_five_by_five_prefix_seven_conditional`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveTailSpectrum.raw_flat_five_by_five_prefix_seven_conditional` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let a real positive semidefinite Gram on two five-dimensional factors give identity quadratic values on every real product. If its six largest raw eigenvalues sum to at least 65/3, its seven largest sum to strictly less than 574/25.

Two orthonormal product inputs have no leading-seven component. A third product input comes from a left or right hyperplane chosen according to the overlap of the first two right factors. Its energy in their span is at most three quarters. A tail trace gap follows by bounding the energy of the orthogonal component.

## References

- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveTailSpectrum.five_by_five_tail_prefix_bounds`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveTailSpectrum.raw_flat_five_by_five_prefix_seven_conditional`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveTailSpectrum.raw_flat_five_by_five_prefix_six_improved`
- Dependency: [D5/S3/Quantum/Foundation/FlatRealCompositionGram](../../Foundation/FlatRealCompositionGram.md)
- Dependency: [D5/S3/Topology/Antipodal/HopfStiefelLowDimensions](../../../Topology/Antipodal/HopfStiefelLowDimensions.md)
