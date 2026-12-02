# Sharp address spacing for three clocks

## Abstract

Three clocks with rates in a fixed four-point catalogue have optimal address spacing at the duration ratio 2:4:13.

**Definition 1.1 (Failure of the proposed optimum).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/ThreeClockSpacing.claim`

*Formalization.* `D5/S3/Geometry/ProbabilityTransport/ThreeClockSpacing.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each of the three states belongs to {-6, -1, 1, 6}. The difference set is {0, ±2, ±5, ±7, ±12}. The weights are nonnegative reals a ≤ b ≤ c with sum 19. An address is a weighted sum of the three states. The spacing test compares two distinct triples, so a collision gives distance zero. The claim says some sorted weights reach at least 2 and either differ from (2, 4, 13) or give all distinct state pairs a distance strictly greater than 2.

**Theorem 1.2 (Exclusion of other sorted weights and of a larger gap).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/ThreeClockSpacing.result`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/ThreeClockSpacing.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At (2, 4, 13), the coefficient triple (5, -2, 0) gives absolute difference exactly 2. Independently, enumerating the 728 nonzero integer differences gives a minimum of 2 at these weights.

For the upper bound, require every nonzero difference d in the catalogue to satisfy |d₁a + d₂b + d₃c| ≥ 2. Use a binary disjunction of the two closed half-planes given by each selected d. Linear arithmetic on the resulting 73 leaves makes 72 infeasible and forces a = 2, b = 4, and c = 13 at the surviving leaf. This considers all sorted nonnegative real durations, including boundary weights.

When weights sum to one, the optimum distance is 2/19. Permuting the weights simply permutes the catalogue coordinates. For the affine clock calibration 3/4 + x/1024, the distance becomes 1/9728. The proposition compares addresses before any spectral measurement. Its spectral application also needs a calibrated observation model.

Nonnegativity is essential to the bound. Changing the sign of one coordinate leaves the set of absolute gaps invariant because the difference catalogue is symmetric. The exact arithmetic gap of the signed sorted weights (−2, 4, 13) is therefore 2. Multiplying all three weights by 19/15 restores their sum to 19 and gives gap 38/15, strictly larger than 2.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/ThreeClockSpacing.claim`
- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/ThreeClockSpacing.result`
