# The fixed-word renewal limit

## Abstract

The fixed-word renewal limit.

**Theorem 1.1 (The empty word has limit one).**

Lean statement: `D5/S3/Combinatorics/Probability/HePostRenewalLimit.tendsto_normalized_empty`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/HePostRenewalLimit.tendsto_normalized_empty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At times 2t the empty-queue probability is positive by the central binomial count. Dividing this probability by itself gives limit one.

**Theorem 1.2 (First-excursion visit probabilities are summable).**

Lean statement: `D5/S3/Combinatorics/Probability/HePostRenewalLimit.summable_r`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/HePostRenewalLimit.summable_r` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a fixed nonempty queue, the ballot bound and the central binomial bounds give decay of order (j+1) to the power minus three halves for the first-excursion visit probabilities.

**Theorem 1.3 (Convergence at a fixed nonempty word).**

Lean statement: `D5/S3/Combinatorics/Probability/HePostRenewalLimit.tendsto_normalized_queue`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/HePostRenewalLimit.tendsto_normalized_queue` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a fixed nonempty word of length k, divide its probability at time 2t+k by the empty-queue probability at time 2t, as in Section 5 of He and Post, arXiv 2512.12077v1. The renewal sum over j at most t/2 converges by summable domination and the fixed-j ratio limit. The remaining sum tends to zero by the ballot bound and the reciprocal square-root bound for the central binomial probabilities.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/HePostRenewalLimit.summable_r`
- Truth anchor: `D5/S3/Combinatorics/Probability/HePostRenewalLimit.tendsto_normalized_empty`
- Truth anchor: `D5/S3/Combinatorics/Probability/HePostRenewalLimit.tendsto_normalized_queue`
- Dependency: [D5/S3/Combinatorics/Probability/HePostStageLaw](HePostStageLaw.md)
