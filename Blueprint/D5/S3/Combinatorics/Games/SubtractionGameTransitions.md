# Transitions between largest-move blocks

## Abstract

Alternating largest-move blocks transport the payoff comparison to every heap.

**Theorem 1.1 (Agreement when the largest move is at least twice the middle move).**

Lean statement: `D5/S3/Combinatorics/Games/SubtractionGameTransitions.all_heaps`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Games/SubtractionGameTransitions.all_heaps` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The remainders below the largest move inherit two-move payoff bounds. In alternating blocks the largest move exchanges the profiles and adds its size to the mover's coordinate. The bounds compare the remaining legal moves.

## References

- Truth anchor: `D5/S3/Combinatorics/Games/SubtractionGameTransitions.all_heaps`
- Dependency: [D5/S3/Combinatorics/Games/SubtractionGameShortMoves](SubtractionGameShortMoves.md)
