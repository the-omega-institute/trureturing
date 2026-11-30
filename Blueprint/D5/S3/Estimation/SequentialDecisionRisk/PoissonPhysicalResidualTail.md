# The strict tail of the physical Poisson discrepancy

## Abstract

Two Poisson factorial shifts give the strict tail of the physical unmarked signed mass.

Let L be the private return length, A=L−1/2, B=L−1, and p_t the Poisson singleton mass at nonnegative intensity t. The unmarked signed mass b_t(k) is p_t(k) times A t²+B t−A k(k−1)−B k. The strict signed tail at j sums b_t(k) over k>j. The calculation uses the physical field before the upward count correction.

**Theorem 1.1 (Exact signed tail).**

Lean statement: `D5/S3/Estimation/SequentialDecisionRisk/PoissonPhysicalResidualTail.residualTail_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/SequentialDecisionRisk/PoissonPhysicalResidualTail.residualTail_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For natural L and every natural cutoff j≥1, the strict tail at intensity t equals −p_t(j)[A(tj+t²)+Bt]. The identity includes t=0. The Poisson recurrences express the tail summand as the difference of two consecutive terms of a summable sequence.

**Theorem 1.2 (Difference of tails at tied labels).**

Lean statement: `D5/S3/Estimation/SequentialDecisionRisk/PoissonPhysicalResidualTail.paired_residualTail_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/SequentialDecisionRisk/PoissonPhysicalResidualTail.paired_residualTail_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let the two nonnegative intensities be j+h and j−h with real h and j≥1. If α p_(j+h)(j)=p_(j−h)(j), then α times the strict tail at j+h minus the strict tail at j−h equals −2h p_(j−h)(j)(3Aj+B). The hypotheses allow j−h=0.

## References

- Truth anchor: `D5/S3/Estimation/SequentialDecisionRisk/PoissonPhysicalResidualTail.paired_residualTail_eq`
- Truth anchor: `D5/S3/Estimation/SequentialDecisionRisk/PoissonPhysicalResidualTail.residualTail_eq`
