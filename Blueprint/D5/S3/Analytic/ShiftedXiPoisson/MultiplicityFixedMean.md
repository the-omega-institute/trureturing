# Fixed first moments in Nyman multiplicity recovery

## Abstract

A fixed first moment leaves a logarithmic recovery obstruction throughout the interior of its feasible interval.

**Theorem 1.1 (The feasible first moments).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/MultiplicityFixedMean.admissible_mean_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/MultiplicityFixedMean.admissible_mean_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For integer q at least two, probability weights on the positive integers with q-th moment at most two attain exactly the first moments in the closed interval from one to one plus the reciprocal of 2 raised to q minus one. The affine line through the first two values of the q-th power function gives the necessary inequality. A distribution supported on the first two multiplicities realizes every value in the interval.

**Theorem 1.2 (Unique weights at the endpoints).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/MultiplicityFixedMean.admissible_endpoint_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/MultiplicityFixedMean.admissible_endpoint_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At first moment one, the excess mean forces all mass onto multiplicity one. At the upper endpoint, equality in the affine bound forces support on multiplicities one and two. The mass and first moment determine both weights.

**Theorem 1.3 (Instability for each interior first moment).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/MultiplicityFixedMean.fixed_mean_coefficient_instability`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/MultiplicityFixedMean.fixed_mean_coefficient_instability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix an interior first moment. For every integer n at least two, take the parity witnesses from the higher-moment instability construction. Mix each with the same two-point distribution to hit the prescribed mean. The retained fraction of the witness can be chosen positive independently of n. The affine moment bound and the unused part of the moment budget make the mixture feasible.

The common distribution cancels in the difference of the two weights. The exact weighted distance and the full-line coefficient difference therefore scale by the retained fraction. The resulting lower bound concerns abstract probability weights. Applying it to actual zeros requires realizing the witness distributions.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/MultiplicityFixedMean.admissible_endpoint_unique`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/MultiplicityFixedMean.admissible_mean_iff`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/MultiplicityFixedMean.fixed_mean_coefficient_instability`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredMultiplicitySamples](AnchoredMultiplicitySamples.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/MultiplicityMomentInstability](MultiplicityMomentInstability.md)
