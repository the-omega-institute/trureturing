# Expansion of a doubly stochastic core

## Abstract

Each core state i of positive integer length ℓ(i) is replaced by its ordered positions. Every nonterminal position advances deterministically, and the terminal position chooses the next core state using Q.

**Definition 1.1 (Expanded transition).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Expansion.transition`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Expansion.transition` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The kernel distinguishes internal deterministic steps from terminal steps to position zero of a successor strand.

**Theorem 1.2 (Row stochasticity).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Expansion.expanded_row`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Expansion.expanded_row` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The expanded transition is row stochastic when the core transition is row stochastic and every length is positive.

**Theorem 1.3 (Column stochasticity).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Expansion.expanded_col`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Expansion.expanded_col` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The expansion preserves column stochasticity under the corresponding positive-length assumption.

**Theorem 1.4 (Reachability of the expansion).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Expansion.expanded_irreducible`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Expansion.expanded_irreducible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Positive paths between core states lift to paths between arbitrary expanded positions under the stated stochastic and positivity hypotheses.

**Theorem 1.5 (Exact first-hit formula).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Expansion.expanded_first_hit`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Expansion.expanded_first_hit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The explicit potential-and-position expression solves the first-step equations of the expanded chain and gives the actual first-hit mean.

## References

- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Expansion.expanded_col`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Expansion.expanded_first_hit`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Expansion.expanded_irreducible`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Expansion.expanded_row`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Expansion.transition`
- Dependency: [D5/S3/Combinatorics/NonBacktracking/ExpandedChain/FirstHit](FirstHit.md)
