# The finite adjacent Poisson decision witness

## Abstract

A bounded reward makes the clamped ceiling optimal and ties every unmarked birth.

Fix natural numbers lo ≤ hi and 0 < h < lo. The parameter labels run from lo−h to hi+h, and the actions from lo to hi+1. With a strictly positive base weight c on these labels, a row of exponent e has weight c(t)t^e. At step j, the increment is supported on j−h and j+h. It equals −1 at j−h and c(j−h)(j−h)^j divided by c(j+h)(j+h)^j at j+h. The reward at action i sums the steps lo ≤ j < i and subtracts its minimum over the actions for the given label. Row-weighted sums omit the positive row normalizer.

**Theorem 1.1 (The marked Poisson exponent).**

Lean statement: `D5/S3/Estimation/SequentialDecisionRisk/ExactAdjacentPoissonBayes.endpoint_density`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/SequentialDecisionRisk/ExactAdjacentPoissonBayes.endpoint_density` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive integer t, the Poisson count weight at k multiplied by t^((r+s)/L) equals exp(−t)t^(k+(r+s)/L)/k!. Here r and s are endpoint lengths in the physical application, where the private return length L is positive.

**Theorem 1.2 (Exact weighted adjacent increment).**

Lean statement: `D5/S3/Estimation/SequentialDecisionRisk/ExactAdjacentPoissonBayes.posterior_step`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/SequentialDecisionRisk/ExactAdjacentPoissonBayes.posterior_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For lo ≤ j ≤ hi and any real exponent e, the row-weighted reward of action j+1 minus that of j equals c(j−h)(j−h)^e times the quantity ((j+h)/(j−h))^(e−j)−1. The increment vanishes at e=j.

**Theorem 1.3 (The clamped ceiling maximizes reward).**

Lean statement: `D5/S3/Estimation/SequentialDecisionRisk/ExactAdjacentPoissonBayes.clamped_optimizer_and_reassignment`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/SequentialDecisionRisk/ExactAdjacentPoissonBayes.clamped_optimizer_and_reassignment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any real exponent e, the ceiling clamped to the action interval belongs to the interval. The row-weighted gain of reassigning it to any action in that interval is nonpositive, including when the exponent has the fractional endpoint contribution.

**Theorem 1.4 (Exact unmarked birth tie).**

Lean statement: `D5/S3/Estimation/SequentialDecisionRisk/ExactAdjacentPoissonBayes.mark_free_birth_equality`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/SequentialDecisionRisk/ExactAdjacentPoissonBayes.mark_free_birth_equality` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each natural count k, evaluate the actions assigned to exponents k and k+1 under the source exponent k. Their row-weighted rewards agree. When k lies outside the step interval the two actions coincide.

**Theorem 1.5 (The Poisson reward lies in the unit interval).**

Lean statement: `D5/S3/Estimation/SequentialDecisionRisk/ExactAdjacentPoissonBayes.poisson_reward_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/SequentialDecisionRisk/ExactAdjacentPoissonBayes.poisson_reward_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With c(t)=exp(−t), every admissible action has reward in [0,1] at every natural label. For each label at most one positive and one negative step can contribute to an interval of steps. The logarithm bound makes the positive step at most one.

**Theorem 1.6 (Aggregate gains of finite moves).**

Lean statement: `D5/S3/Estimation/SequentialDecisionRisk/ExactAdjacentPoissonBayes.finite_reassignment_and_birth`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/SequentialDecisionRisk/ExactAdjacentPoissonBayes.finite_reassignment_and_birth` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each move has a source and destination triple of two endpoint lengths in [0,L) and a natural count. The source weights include its factor 1/k!. For any finite family of moves with nonnegative rates, the rate-weighted gain sums to a nonpositive value. For any finite set of counts and real birth rates, the gain summed over births k to k+1 at the unmarked endpoints is zero.

**Theorem 1.7 (Half-L1 control for finite zero-mass fields).**

Lean statement: `D5/S3/Estimation/SequentialDecisionRisk/ExactAdjacentPoissonBayes.poisson_zero_mass_pairing`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/SequentialDecisionRisk/ExactAdjacentPoissonBayes.poisson_zero_mass_pairing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a fixed natural label, take a nonempty finite set of observations, each with an assigned real exponent. For any signed field of total mass zero, the negative pairing against the Poisson reward evaluated at the clamped actions is at most one half of the sum of absolute signed masses.

These are the finite decision ingredients of the exact-slope argument for Meyerovitch and Young’s Question 6.1. Identifying the physical deficiency with its variational problem and taking the ordered large-horizon and large-interval limits require further results.

## References

- Truth anchor: `D5/S3/Estimation/SequentialDecisionRisk/ExactAdjacentPoissonBayes.clamped_optimizer_and_reassignment`
- Truth anchor: `D5/S3/Estimation/SequentialDecisionRisk/ExactAdjacentPoissonBayes.endpoint_density`
- Truth anchor: `D5/S3/Estimation/SequentialDecisionRisk/ExactAdjacentPoissonBayes.finite_reassignment_and_birth`
- Truth anchor: `D5/S3/Estimation/SequentialDecisionRisk/ExactAdjacentPoissonBayes.mark_free_birth_equality`
- Truth anchor: `D5/S3/Estimation/SequentialDecisionRisk/ExactAdjacentPoissonBayes.poisson_reward_bounds`
- Truth anchor: `D5/S3/Estimation/SequentialDecisionRisk/ExactAdjacentPoissonBayes.poisson_zero_mass_pairing`
- Truth anchor: `D5/S3/Estimation/SequentialDecisionRisk/ExactAdjacentPoissonBayes.posterior_step`
- Dependency: [D5/S3/Estimation/DataProcessing/InversePreparationOscillation](../DataProcessing/InversePreparationOscillation.md)
