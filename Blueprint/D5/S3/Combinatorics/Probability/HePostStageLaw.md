# Fair stage transitions and visit weights

## Abstract

Fair stage transitions and visit weights.

**Theorem 1.1 (Renewal in fair probabilities).**

Lean statement: `D5/S3/Combinatorics/Probability/HePostStageLaw.q_renewal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/HePostStageLaw.q_renewal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every length-n bit string has weight 2 to the power minus n. The weights multiply across the last-empty split, giving the exact convolution of empty-queue probability with first-excursion visit probability.

**Theorem 1.2 (Positive stage lengths).**

Lean statement: `D5/S3/Combinatorics/Probability/HePostStageLaw.hasSum_lengthMass_mul_exitMass`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/HePostStageLaw.hasSum_lengthMass_mul_exitMass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At stage index h, the positive length l+1 has mass h to the power l divided by (h+1) to the power l+2, conditional on the initial color. The initial length is one. Summing the binomial transition weights over l gives the same law at index h+1 for each positive exit length. Exits of length zero terminate the excursion. Summing the geometric law over positive lengths gives the survival mass 1/(h+1) at stage h, also equal to one at h=0.

**Theorem 1.3 (One term of the visit series).**

Lean statement: `D5/S3/Combinatorics/Probability/HePostStageLaw.hasSum_lengthMass_mul_visitMass`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/HePostStageLaw.hasSum_lengthMass_mul_visitMass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With a positive and b arbitrary, sum the binomial visit weights over starting lengths a+d. The factor one half accounts for the fair initial color and the alternating stage colors. The result is h to the power a−1 times (h+1) to the power b, divided by the product of (h+1) to the power a and (h+2) to the power b+1.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/HePostStageLaw.hasSum_lengthMass_mul_exitMass`
- Truth anchor: `D5/S3/Combinatorics/Probability/HePostStageLaw.hasSum_lengthMass_mul_visitMass`
- Truth anchor: `D5/S3/Combinatorics/Probability/HePostStageLaw.q_renewal`
- Dependency: [D5/S3/Combinatorics/Probability/HePostGreedyQueue](HePostGreedyQueue.md)
