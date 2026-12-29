# Two-move payoff profiles

## Abstract

The two-move payoff profiles give the initial cases for the three-move induction.

**Theorem 1.1 (Score agreement with two moves).**

Lean statement: `D5/S3/Combinatorics/Games/SubtractionGameShortMoves.score_agreement`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Games/SubtractionGameShortMoves.score_agreement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For two moves, the profile below the larger move follows the smaller move alone. When the larger move is at least twice the smaller, the larger move attains both extrema once it is legal. For closer moves, the short-move invariant supplies the same payoff comparison.

## References

- Truth anchor: `D5/S3/Combinatorics/Games/SubtractionGameShortMoves.score_agreement`
- Dependency: [D5/S3/Combinatorics/Games/SubtractionGameRecurrence](SubtractionGameRecurrence.md)
