# Lower coordinate tail supports on the simplex

## Abstract

Lower coordinate tail supports on the simplex

**Theorem 1.1 (Minimum energy with uncounted coordinates).**

Lean statement: `D5/S3/Topology/Measures/SphericalFourthLowerTail.low_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/SphericalFourthLowerTail.low_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dimitris Bertsimas and Ioana Popescu (2005). *Optimal Inequalities in Probability Theory: A Convex Optimization Approach*. DOI: [10.1137/S1052623401399903](https://doi.org/10.1137/S1052623401399903).

*Commentary.*

For a squared profile y on the unit simplex and dt < 1, let s contain j coordinates at most t. The sum of deviations yᵢ − t outside s is at least 1 − dt > 0, so j < d. Cauchy–Schwarz on those deviations gives H ≥ jt² + (1 − jt)²/(d − j), where H = ∑ᵢ yᵢ². A strict inequality yᵢ < t at any coordinate in s makes the energy inequality strict.

**Theorem 1.2 (Adjacent supports for the threshold count).**

Lean statement: `D5/S3/Topology/Measures/SphericalFourthLowerTail.low_adjacent_support`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/SphericalFourthLowerTail.low_adjacent_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dimitris Bertsimas and Ioana Popescu (2005). *Optimal Inequalities in Probability Theory: A Convex Optimization Approach*. DOI: [10.1137/S1052623401399903](https://doi.org/10.1137/S1052623401399903).

*Commentary.*

For j + 1 < d, the line joining the adjacent knots (lowerEnergy d t j, d − j) and (lowerEnergy d t (j + 1), d − j − 1) lies below the count at the energy of every simplex profile. Choose the uncounted set to be yᵢ ≤ t for the strict event or yᵢ < t for the closed event. For the closed event the line is strict whenever that set is nonempty.

**Theorem 1.3 (Maximum energy under a coordinate cap).**

Lean statement: `D5/S3/Topology/Measures/SphericalFourthLowerTail.capped_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/SphericalFourthLowerTail.capped_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dimitris Bertsimas and Ioana Popescu (2005). *Optimal Inequalities in Probability Theory: A Convex Optimization Approach*. DOI: [10.1137/S1052623401399903](https://doi.org/10.1137/S1052623401399903).

*Commentary.*

When 0 < t ≤ 1 and every coordinate is at most t, let K be the largest integer up to d with Kt ≤ 1. The energy is at most Kt² + (1 − Kt)², including when the residual 1 − Kt vanishes. The inequality is strict when every coordinate is below t. The proof adds one coordinate at a time and carries a full t into the packed mass whenever the residual reaches t.

## References

- Truth anchor: `D5/S3/Topology/Measures/SphericalFourthLowerTail.capped_energy`
- Truth anchor: `D5/S3/Topology/Measures/SphericalFourthLowerTail.low_adjacent_support`
- Truth anchor: `D5/S3/Topology/Measures/SphericalFourthLowerTail.low_energy`
- Dependency: [D5/S3/Topology/Measures/SphericalFourthTail](SphericalFourthTail.md)
