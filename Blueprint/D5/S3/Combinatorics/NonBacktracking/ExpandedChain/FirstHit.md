# Censored first hitting times

## Abstract

For a finite Markov chain, the first visit includes time zero. The mean is the supremum of finite product-measure expectations of the censored first visit.

**Definition 1.1 (Censored first visit).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/FirstHit.firstVisit`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/FirstHit.firstVisit` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The recursion stops immediately at the target and otherwise counts one transition before continuing.

**Definition 1.2 (Finite-horizon mean).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/FirstHit.truncatedFirstHit`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/FirstHit.truncatedFirstHit` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Sum the censored first visits with the product weights of all length-n futures.

**Definition 1.3 (First-hit mean).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/FirstHit.firstHit`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/FirstHit.firstHit` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Take the supremum over finite horizons.

**Theorem 1.4 (First-step recurrence).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/FirstHit.truncated_succ`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/FirstHit.truncated_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

For a row-stochastic kernel the next censored mean is zero at the target and one plus the kernel average elsewhere.

**Theorem 1.5 (Uniqueness of a zero-boundary solution).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/FirstHit.first_hit_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/FirstHit.first_hit_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

When every state can reach the target through positive transitions, a maximum principle applied to the difference of two solutions proves uniqueness.

**Theorem 1.6 (Convergence to the first-hit solution).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/FirstHit.first_hit_of_solution`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/FirstHit.first_hit_of_solution` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Any solution to the zero-boundary first-step equations equals the actual first-hit mean, with convergence of censored expectations.

## References

- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/FirstHit.firstHit`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/FirstHit.firstVisit`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/FirstHit.first_hit_of_solution`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/FirstHit.first_hit_unique`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/FirstHit.truncatedFirstHit`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/FirstHit.truncated_succ`
- Dependency: [D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Fundamental](Fundamental.md)
- Dependency: [D5/S3/Estimation/SequentialDecisionRisk/FiniteMarkovEverHit](../../../Estimation/SequentialDecisionRisk/FiniteMarkovEverHit.md)
