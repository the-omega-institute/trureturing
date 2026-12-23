# Sharp lower spherical coordinate tails

## Abstract

Sharp lower spherical coordinate tails

**Theorem 1.1 (Boundary coverage).**

Lean statement: `D5/S3/Topology/Measures/SphericalFourthLowerTailExtrema.boundary_exists`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/SphericalFourthLowerTailExtrema.boundary_exists` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dimitris Bertsimas and Ioana Popescu (2005). *Optimal Inequalities in Probability Theory: A Convex Optimization Approach*. DOI: [10.1137/S1052623401399903](https://doi.org/10.1137/S1052623401399903).

*Commentary.*

For t ≤ 1, every feasible scaled moment c between 1/d and 1 is covered by the low adjacent knots, the low final segment, the mean threshold, the packed cap, or the terminal threshold. The uniform moment has its own boundary clause when t ≤ 1/d.

**Theorem 1.2 (Lower probabilities and closed attainment).**

Lean statement: `D5/S3/Topology/Measures/SphericalFourthLowerTailExtrema.sharp_lower_tails`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/SphericalFourthLowerTailExtrema.sharp_lower_tails` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dimitris Bertsimas and Ioana Popescu (2005). *Optimal Inequalities in Probability Theory: A Convex Optimization Approach*. DOI: [10.1137/S1052623401399903](https://doi.org/10.1137/S1052623401399903).

*Commentary.*

For a permutation-invariant real sphere law and 0 < t ≤ 1, the scaled coordinate fourth moment is the expected simplex energy and the threshold count is d times the coordinate probability. Integrating the affine supports and using exact-moment orbit mixtures proves the strict minimum and the closed infimum. Below the mean threshold, the closed minimum exists at the uniform moment and above the last low knot. Between the mean and one, it exists below packed energy and at the axis moment. The separate mean and terminal formulas always attain their closed minima, including the one-dimensional case.

## References

- Truth anchor: `D5/S3/Topology/Measures/SphericalFourthLowerTailExtrema.boundary_exists`
- Truth anchor: `D5/S3/Topology/Measures/SphericalFourthLowerTailExtrema.sharp_lower_tails`
- Dependency: [D5/S3/Topology/Measures/SphericalFourthLowerTail](SphericalFourthLowerTail.md)
