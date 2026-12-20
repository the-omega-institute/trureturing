# The physical four-source latitude near balance

## Abstract

Physical latitude feasibility and the threshold near balance.

**Theorem 1.1 (The actual two-spinor companion realizes one half with rank-one slack).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeExactHalf.rank_one_half_certificate`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeExactHalf.rank_one_half_certificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write the source latitude as (1−s)/2. For s²≤1/2 the two spinor rows give a unit vector at each site. The first two site vectors are orthogonal. The calibrated slack is one half of the outer product of a vector whose four coordinates have modulus one. The shared calibrated matrix is the one built from the original source Gram.

**Theorem 1.2 (A cubic lower bound and the literal one-half upper bound).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeExactHalf.central_threshold_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeExactHalf.central_threshold_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Put s=|1−2b| and assume s²≤1/2. The infimum of actual feasible thresholds is at most 1/2 and at least the larger of 1/2−s² and 1/2−s³(2−s)/(1−s)². The lower proof uses Fourier tests on each actual companion Gram. The upper proof gives a literal two-spinor witness. The difference from one half is of cubic order or smaller near the balanced latitude.

**Theorem 1.3 (At balance exactly the thresholds at least one half are feasible).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeExactHalf.balanced_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeExactHalf.balanced_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The lower bound at b=1/2 and the half witness give both implications. Raising the threshold adds a positive-semidefinite all-ones term to the calibrated slack.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeExactHalf.balanced_exact`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeExactHalf.central_threshold_bounds`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeExactHalf.rank_one_half_certificate`
- Dependency: [D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeSupplier](PhysicalLatitudeSupplier.md)
