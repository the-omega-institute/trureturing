# The fixed-word renewal limit

## Abstract

The fixed-word renewal limit.

At times 2t the empty-queue probability is positive by the central binomial count. Dividing this probability by itself gives c(ε)=1 in the normalization of He and Post.

**Theorem 1.1 (First-excursion visit probabilities are summable).**

Lean statement: `D5/S3/Combinatorics/Probability/HePostRenewalLimit.summable_r`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/HePostRenewalLimit.summable_r` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xiaoyu He, Logan Post (2025). *Asymptotically half of binary words are shuffle squares*. DOI: [10.48550/arXiv.2512.12077](https://doi.org/10.48550/arXiv.2512.12077). URL: <https://arxiv.org/abs/2512.12077v1>.

*Commentary.*

For a fixed nonempty queue, the ballot bound and the central binomial bounds give an upper bound by a constant times (j+1) to the power minus three halves for the first-excursion visit probabilities.

**Theorem 1.2 (Convergence at a fixed nonempty word).**

Lean statement: `D5/S3/Combinatorics/Probability/HePostRenewalLimit.tendsto_normalized_queue`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/HePostRenewalLimit.tendsto_normalized_queue` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xiaoyu He, Logan Post (2025). *Asymptotically half of binary words are shuffle squares*. DOI: [10.48550/arXiv.2512.12077](https://doi.org/10.48550/arXiv.2512.12077). URL: <https://arxiv.org/abs/2512.12077v1>.

*Commentary.*

For a fixed nonempty word of length k, divide its probability at time 2t+k by the empty-queue probability at time 2t, as in Section 5 of He and Post, arXiv 2512.12077v1. The renewal sum over j at most t/2 converges by summable domination and the fixed-j ratio limit. The remaining sum tends to zero by the ballot bound and the reciprocal square-root bound for the central binomial probabilities.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/HePostRenewalLimit.summable_r`
- Truth anchor: `D5/S3/Combinatorics/Probability/HePostRenewalLimit.tendsto_normalized_queue`
- Dependency: [D5/S3/Combinatorics/Probability/HePostStageLaw](HePostStageLaw.md)
