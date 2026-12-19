# The stationary tester certifies the fixed-source positive phase relaxation

## Abstract

The stationary tester certifies the fixed-source positive phase relaxation

**Theorem 1.1 (Contract the actual fixed-source Hadamard variation with its stationary tester).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/StationaryElliptopeExactness.stationary_hadamard_contraction`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/StationaryElliptopeExactness.stationary_hadamard_contraction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The original signed reciprocal identity converts the off-diagonal variation into the product-Gram kernel expectation. The equal diagonal eliminates the diagonal slack; the source matrix is held fixed in the actual target gauge.

**Theorem 1.2 (Every positive phase factor with zero leakage is the original phase under a simple tester kernel).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/StationaryElliptopeExactness.equal_trace_forces_phase`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/StationaryElliptopeExactness.equal_trace_forces_phase` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The pairing with an arbitrary Gram factor splits into the sum of the tester energy of its columns. If the pairing vanishes, every column has zero energy. A one-dimensional tester kernel then identifies each column up to its scalar, and one unit phase diagonal identifies the total scalar mass. No rank-one assumption is made on the comparator.

**Theorem 1.3 (The stationary gap controls every feasible comparator and fixes both matrices at equality).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/StationaryElliptopeExactness.stationary_elliptope_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/StationaryElliptopeExactness.stationary_elliptope_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For fixed actual source Gram, allow the replacement phase matrix to be any positive Gram with diagonal equal to its objective. The coherent original joint table gives an affine constraint. The objective gap is twice the positive slack multiplier times the comparator product-Gram expectation on the original kernel ray, plus the nonnegative comparator phase leakage. When the tester has a one-dimensional space of zero real quadratic form, a feasible comparator at equality has exactly the reference phase Gram and product Gram. This gives a unique minimizer when the reference threshold is feasible. This consumes calibrated stationarity, positivity and nonzero source entries; it does not infer them from a passing relaxation or resolve general recovery.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/StationaryElliptopeExactness.equal_trace_forces_phase`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/StationaryElliptopeExactness.stationary_elliptope_exact`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/StationaryElliptopeExactness.stationary_hadamard_contraction`
