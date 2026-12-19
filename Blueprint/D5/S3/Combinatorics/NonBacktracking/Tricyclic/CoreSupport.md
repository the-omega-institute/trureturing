# Transition certificates on the listed cores

## Abstract

The rational row transition is cast to real entries. Exact checks supply stochasticity and strictly decreasing distance witnesses for positive paths.

**Theorem 1.1 (Reversal properties).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.reverse_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.reverse_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Reversal is involutive, has no fixed dart, preserves the edge, and exchanges the head and tail.

**Theorem 1.2 (Row and column sums).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.transitionReal_stochastic`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.transitionReal_stochastic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Every real core transition is doubly stochastic.

**Theorem 1.3 (Positive reachability).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.transitionReal_reaches`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.transitionReal_reaches` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Every pair of core darts is connected by a positive-transition path, proved by descent in a checked distance table.

## References

- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.reverse_spec`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.transitionReal_reaches`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.transitionReal_stochastic`
- Dependency: [D5/S3/Combinatorics/NonBacktracking/Tricyclic/Core](Core.md)
