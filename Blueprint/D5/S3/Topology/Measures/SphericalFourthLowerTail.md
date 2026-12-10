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

For dt < 1 and j + 1 < d, the line joining the adjacent knots (lowerEnergy d t j, d − j) and (lowerEnergy d t (j + 1), d − j − 1) lies below the count at the energy of every simplex profile. Choose the uncounted set to be yᵢ ≤ t for the strict event or yᵢ < t for the closed event. For the closed event the line is strict whenever that set is nonempty.

**Theorem 1.3 (Maximum energy under a coordinate cap).**

Lean statement: `D5/S3/Topology/Measures/SphericalFourthLowerTail.capped_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/SphericalFourthLowerTail.capped_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dimitris Bertsimas and Ioana Popescu (2005). *Optimal Inequalities in Probability Theory: A Convex Optimization Approach*. DOI: [10.1137/S1052623401399903](https://doi.org/10.1137/S1052623401399903).

*Commentary.*

When 0 < t ≤ 1 and every coordinate is at most t, let K be the largest integer up to d with Kt ≤ 1. The energy is at most Kt² + (1 − Kt)², including when the residual 1 − Kt vanishes. The inequality is strict when every coordinate is below t. The proof adds one coordinate at a time and carries a full t into the packed mass whenever the residual reaches t.

**Theorem 1.4 (Exact low strict knots).**

Lean statement: `D5/S3/Topology/Measures/SphericalFourthLowerTail.low_strict_profile`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/SphericalFourthLowerTail.low_strict_profile` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dimitris Bertsimas and Ioana Popescu (2005). *Optimal Inequalities in Probability Theory: A Convex Optimization Approach*. DOI: [10.1137/S1052623401399903](https://doi.org/10.1137/S1052623401399903).

*Commentary.*

With j coordinates equal to t and all other coordinates equal to (1 − jt)/(d − j), the energy is lowerEnergy d t j and exactly d − j squares exceed t.

**Theorem 1.5 (Perturbed low closed knots).**

Lean statement: `D5/S3/Topology/Measures/SphericalFourthLowerTail.low_closed_profile`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/SphericalFourthLowerTail.low_closed_profile` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dimitris Bertsimas and Ioana Popescu (2005). *Optimal Inequalities in Probability Theory: A Convex Optimization Approach*. DOI: [10.1137/S1052623401399903](https://doi.org/10.1137/S1052623401399903).

*Commentary.*

Replacing the j uncounted coordinates by s < t changes the energy to lowerEnergy d s j and keeps the closed count at d − j. This also gives count one at the mean threshold when d > 1 and j = d − 1.

**Theorem 1.6 (Packed capped profile).**

Lean statement: `D5/S3/Topology/Measures/SphericalFourthLowerTail.packed_cap_profile`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/SphericalFourthLowerTail.packed_cap_profile` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dimitris Bertsimas and Ioana Popescu (2005). *Optimal Inequalities in Probability Theory: A Convex Optimization Approach*. DOI: [10.1137/S1052623401399903](https://doi.org/10.1137/S1052623401399903).

*Commentary.*

Above the mean threshold, K full copies of the cap and one residual coordinate fit in dimension d. Their energy is Kt² + (1 − Kt)² and each coordinate is at most t.

**Theorem 1.7 (Uniform moment identity).**

Lean statement: `D5/S3/Topology/Measures/SphericalFourthLowerTail.energy_eq_uniform_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/SphericalFourthLowerTail.energy_eq_uniform_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dimitris Bertsimas and Ioana Popescu (2005). *Optimal Inequalities in Probability Theory: A Convex Optimization Approach*. DOI: [10.1137/S1052623401399903](https://doi.org/10.1137/S1052623401399903).

*Commentary.*

On the unit simplex, the difference between the energy and 1/d is the sum of squared deviations from 1/d. Its vanishing forces every coordinate to equal 1/d.

**Theorem 1.8 (Axis moment identity).**

Lean statement: `D5/S3/Topology/Measures/SphericalFourthLowerTail.energy_eq_one_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/SphericalFourthLowerTail.energy_eq_one_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dimitris Bertsimas and Ioana Popescu (2005). *Optimal Inequalities in Probability Theory: A Convex Optimization Approach*. DOI: [10.1137/S1052623401399903](https://doi.org/10.1137/S1052623401399903).

*Commentary.*

At energy one, each product yᵢ(1 − yᵢ) vanishes. The simplex constraint then puts all mass on one coordinate.

**Theorem 1.9 (Approaching a cap from below).**

Lean statement: `D5/S3/Topology/Measures/SphericalFourthLowerTail.strict_cap_approximation`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/SphericalFourthLowerTail.strict_cap_approximation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dimitris Bertsimas and Ioana Popescu (2005). *Optimal Inequalities in Probability Theory: A Convex Optimization Approach*. DOI: [10.1137/S1052623401399903](https://doi.org/10.1137/S1052623401399903).

*Commentary.*

A convex combination with a strictly capped simplex profile moves every coordinate below the cap. The energy tends to the original energy as the mixing weight tends to zero.

**Theorem 1.10 (Attained low strict segments).**

Lean statement: `D5/S3/Topology/Measures/SphericalFourthLowerTail.low_adjacent_strict_orbits`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/SphericalFourthLowerTail.low_adjacent_strict_orbits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dimitris Bertsimas and Ioana Popescu (2005). *Optimal Inequalities in Probability Theory: A Convex Optimization Approach*. DOI: [10.1137/S1052623401399903](https://doi.org/10.1137/S1052623401399903).

*Commentary.*

Choose two consecutive low strict profiles and use the unique orbit mixing weight that gives the required fourth moment.

**Theorem 1.11 (Exact-moment approximation of the low closed segments).**

Lean statement: `D5/S3/Topology/Measures/SphericalFourthLowerTail.low_adjacent_closed_orbits`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/SphericalFourthLowerTail.low_adjacent_closed_orbits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dimitris Bertsimas and Ioana Popescu (2005). *Optimal Inequalities in Probability Theory: A Convex Optimization Approach*. DOI: [10.1137/S1052623401399903](https://doi.org/10.1137/S1052623401399903).

*Commentary.*

Choose both profile parameters just below t and recompute the orbit mixing weight at the specified moment. The closed probability approaches the adjacent support value.

**Theorem 1.12 (Final low strict segment).**

Lean statement: `D5/S3/Topology/Measures/SphericalFourthLowerTail.low_final_strict_orbits`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/SphericalFourthLowerTail.low_final_strict_orbits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dimitris Bertsimas and Ioana Popescu (2005). *Optimal Inequalities in Probability Theory: A Convex Optimization Approach*. DOI: [10.1137/S1052623401399903](https://doi.org/10.1137/S1052623401399903).

*Commentary.*

The final strict knot and the axis both have count one, so their orbit mixtures preserve that count.

**Theorem 1.13 (Final low closed segment).**

Lean statement: `D5/S3/Topology/Measures/SphericalFourthLowerTail.low_final_closed_orbits`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/SphericalFourthLowerTail.low_final_closed_orbits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dimitris Bertsimas and Ioana Popescu (2005). *Optimal Inequalities in Probability Theory: A Convex Optimization Approach*. DOI: [10.1137/S1052623401399903](https://doi.org/10.1137/S1052623401399903).

*Commentary.*

Above the last low knot, a count-one profile with energy below the prescribed moment can be mixed with the axis.

**Theorem 1.14 (Strict probability at the mean threshold).**

Lean statement: `D5/S3/Topology/Measures/SphericalFourthLowerTail.mean_strict_orbits`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/SphericalFourthLowerTail.mean_strict_orbits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dimitris Bertsimas and Ioana Popescu (2005). *Optimal Inequalities in Probability Theory: A Convex Optimization Approach*. DOI: [10.1137/S1052623401399903](https://doi.org/10.1137/S1052623401399903).

*Commentary.*

The uniform and axis orbits have strict counts zero and one. Their mixture gives the probability (c − 1/d)/(d(1 − 1/d)).

**Theorem 1.15 (Closed probability at the mean threshold).**

Lean statement: `D5/S3/Topology/Measures/SphericalFourthLowerTail.mean_closed_orbits`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/SphericalFourthLowerTail.mean_closed_orbits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dimitris Bertsimas and Ioana Popescu (2005). *Optimal Inequalities in Probability Theory: A Convex Optimization Approach*. DOI: [10.1137/S1052623401399903](https://doi.org/10.1137/S1052623401399903).

*Commentary.*

For every nonuniform moment, the perturbed count-one profile and the axis realize closed probability 1/d.

**Theorem 1.16 (Full closed probability on the uniform orbit).**

Lean statement: `D5/S3/Topology/Measures/SphericalFourthLowerTail.uniform_closed_orbit`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/SphericalFourthLowerTail.uniform_closed_orbit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dimitris Bertsimas and Ioana Popescu (2005). *Optimal Inequalities in Probability Theory: A Convex Optimization Approach*. DOI: [10.1137/S1052623401399903](https://doi.org/10.1137/S1052623401399903).

*Commentary.*

At thresholds at most 1/d, every coordinate square of the uniform orbit meets the closed threshold.

**Theorem 1.17 (Strict probability on the uniform orbit).**

Lean statement: `D5/S3/Topology/Measures/SphericalFourthLowerTail.uniform_strict_orbit`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/SphericalFourthLowerTail.uniform_strict_orbit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dimitris Bertsimas and Ioana Popescu (2005). *Optimal Inequalities in Probability Theory: A Convex Optimization Approach*. DOI: [10.1137/S1052623401399903](https://doi.org/10.1137/S1052623401399903).

*Commentary.*

Every coordinate square on the uniform orbit is 1/d, so the strict probability is the indicator of t < 1/d.

**Theorem 1.18 (Closed probability on the axis orbit).**

Lean statement: `D5/S3/Topology/Measures/SphericalFourthLowerTail.axis_closed_orbit`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/SphericalFourthLowerTail.axis_closed_orbit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dimitris Bertsimas and Ioana Popescu (2005). *Optimal Inequalities in Probability Theory: A Convex Optimization Approach*. DOI: [10.1137/S1052623401399903](https://doi.org/10.1137/S1052623401399903).

*Commentary.*

At each positive threshold at most one, the axis profiles count one coordinate.

**Theorem 1.19 (Witnesses at threshold one).**

Lean statement: `D5/S3/Topology/Measures/SphericalFourthLowerTail.terminal_orbits`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/SphericalFourthLowerTail.terminal_orbits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dimitris Bertsimas and Ioana Popescu (2005). *Optimal Inequalities in Probability Theory: A Convex Optimization Approach*. DOI: [10.1137/S1052623401399903](https://doi.org/10.1137/S1052623401399903).

*Commentary.*

Every feasible moment admits a strict zero probability. Below the axis moment, a nearly axial profile with all squares below one can be mixed with the uniform orbit to realize closed zero probability.

**Theorem 1.20 (Attainment above the mean threshold).**

Lean statement: `D5/S3/Topology/Measures/SphericalFourthLowerTail.high_strict_orbits`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/SphericalFourthLowerTail.high_strict_orbits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dimitris Bertsimas and Ioana Popescu (2005). *Optimal Inequalities in Probability Theory: A Convex Optimization Approach*. DOI: [10.1137/S1052623401399903](https://doi.org/10.1137/S1052623401399903).

*Commentary.*

The packed cap has strict count zero. Mix with the uniform orbit below packed energy and with the axis above packed energy.

**Theorem 1.21 (Closed probability zero below packed energy).**

Lean statement: `D5/S3/Topology/Measures/SphericalFourthLowerTail.high_zero_closed_orbits`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/SphericalFourthLowerTail.high_zero_closed_orbits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dimitris Bertsimas and Ioana Popescu (2005). *Optimal Inequalities in Probability Theory: A Convex Optimization Approach*. DOI: [10.1137/S1052623401399903](https://doi.org/10.1137/S1052623401399903).

*Commentary.*

At a moment strictly below packed energy, a strictly capped profile with larger energy and the uniform profile give an exact orbit mixture.

**Theorem 1.22 (Exact-moment approximation at or above packed energy).**

Lean statement: `D5/S3/Topology/Measures/SphericalFourthLowerTail.high_final_closed_orbits`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/SphericalFourthLowerTail.high_final_closed_orbits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dimitris Bertsimas and Ioana Popescu (2005). *Optimal Inequalities in Probability Theory: A Convex Optimization Approach*. DOI: [10.1137/S1052623401399903](https://doi.org/10.1137/S1052623401399903).

*Commentary.*

Mix strictly capped profiles approaching the packed profile with the axis. Adjust the weight to hold the moment fixed and approach the closed affine boundary.

## References

- Truth anchor: `D5/S3/Topology/Measures/SphericalFourthLowerTail.axis_closed_orbit`
- Truth anchor: `D5/S3/Topology/Measures/SphericalFourthLowerTail.capped_energy`
- Truth anchor: `D5/S3/Topology/Measures/SphericalFourthLowerTail.energy_eq_one_iff`
- Truth anchor: `D5/S3/Topology/Measures/SphericalFourthLowerTail.energy_eq_uniform_iff`
- Truth anchor: `D5/S3/Topology/Measures/SphericalFourthLowerTail.high_final_closed_orbits`
- Truth anchor: `D5/S3/Topology/Measures/SphericalFourthLowerTail.high_strict_orbits`
- Truth anchor: `D5/S3/Topology/Measures/SphericalFourthLowerTail.high_zero_closed_orbits`
- Truth anchor: `D5/S3/Topology/Measures/SphericalFourthLowerTail.low_adjacent_closed_orbits`
- Truth anchor: `D5/S3/Topology/Measures/SphericalFourthLowerTail.low_adjacent_strict_orbits`
- Truth anchor: `D5/S3/Topology/Measures/SphericalFourthLowerTail.low_adjacent_support`
- Truth anchor: `D5/S3/Topology/Measures/SphericalFourthLowerTail.low_closed_profile`
- Truth anchor: `D5/S3/Topology/Measures/SphericalFourthLowerTail.low_energy`
- Truth anchor: `D5/S3/Topology/Measures/SphericalFourthLowerTail.low_final_closed_orbits`
- Truth anchor: `D5/S3/Topology/Measures/SphericalFourthLowerTail.low_final_strict_orbits`
- Truth anchor: `D5/S3/Topology/Measures/SphericalFourthLowerTail.low_strict_profile`
- Truth anchor: `D5/S3/Topology/Measures/SphericalFourthLowerTail.mean_closed_orbits`
- Truth anchor: `D5/S3/Topology/Measures/SphericalFourthLowerTail.mean_strict_orbits`
- Truth anchor: `D5/S3/Topology/Measures/SphericalFourthLowerTail.packed_cap_profile`
- Truth anchor: `D5/S3/Topology/Measures/SphericalFourthLowerTail.strict_cap_approximation`
- Truth anchor: `D5/S3/Topology/Measures/SphericalFourthLowerTail.terminal_orbits`
- Truth anchor: `D5/S3/Topology/Measures/SphericalFourthLowerTail.uniform_closed_orbit`
- Truth anchor: `D5/S3/Topology/Measures/SphericalFourthLowerTail.uniform_strict_orbit`
- Dependency: [D5/S3/Topology/Measures/SphericalFourthStrictTail](SphericalFourthStrictTail.md)
