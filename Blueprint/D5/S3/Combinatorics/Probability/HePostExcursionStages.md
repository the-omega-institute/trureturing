# The He–Post limit for every two-run word

## Abstract

The He–Post limit for every two-run word.

**Theorem 1.1 (The excursion visit sum by stages).**

Lean statement: `D5/S3/Combinatorics/Probability/HePostExcursionStages.tsum_excursion_twoRuns`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/HePostExcursionStages.tsum_excursion_twoRuns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xiaoyu He, Logan Post (2025). *Asymptotically half of binary words are shuffle squares*. DOI: [10.48550/arXiv.2512.12077](https://doi.org/10.48550/arXiv.2512.12077). URL: <https://arxiv.org/abs/2512.12077v1>.

*Commentary.*

Every finite first-excursion input ending at the specified word decomposes into the initial bit, a sequence of completed stages with positive exit lengths, and an input staying in the final stage. The decomposition is a bijection. Summing the fair weights by total input length gives the excursion visit sum, and summing by stage index gives the series of stage contributions.

**Theorem 1.2 (Exact fixed-word limit).**

Lean statement: `D5/S3/Combinatorics/Probability/HePostExcursionStages.tendsto_twoRuns`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/HePostExcursionStages.tendsto_twoRuns` (`✓ std3`). ∎

*Resolves.* `Problems/he-post-2025-greedy-queue-two-run-limit` (proved) by `D5/S3/Combinatorics/Probability/HePostExcursionStages.tendsto_twoRuns`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"he-post-2025-greedy-queue-two-run-limit","declaration_gid":"D5/S3/Combinatorics/Probability/HePostExcursionStages.tendsto_twoRuns","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Xiaoyu He, Logan Post (2025). *Asymptotically half of binary words are shuffle squares*. DOI: [10.48550/arXiv.2512.12077](https://doi.org/10.48550/arXiv.2512.12077). URL: <https://arxiv.org/abs/2512.12077v1>.

*Commentary.*

For either head bit i, let w consist of a copies of i followed by b copies of its complement, with a positive and b arbitrary. The ratio of the probability of w at time 2t+a+b to the empty-queue probability at time 2t tends to the sum over h from zero of h to the power a−1 times (h+1) to the power b divided by (h+1) to the power a times (h+2) to the power b+1. All exponents are natural, so the h=0 term uses 0⁰=1 when a=1. The case b=0 gives the monochromatic word. The stage decomposition and last-empty renewal give this series for the general limit requested in Section 5 of He and Post.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/HePostExcursionStages.tendsto_twoRuns`
- Truth anchor: `D5/S3/Combinatorics/Probability/HePostExcursionStages.tsum_excursion_twoRuns`
- Dependency: [D5/S3/Combinatorics/Probability/HePostRenewalLimit](HePostRenewalLimit.md)
