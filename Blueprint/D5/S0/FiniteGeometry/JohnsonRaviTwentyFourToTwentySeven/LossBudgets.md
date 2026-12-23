# Directional loss budgets for greedy opposite pairs

## Abstract

Directional loss budgets for greedy opposite pairs

**Theorem 1.1 (The loss budget from deleting one pair at 25 shifts).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/LossBudgets.budget25`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/LossBudgets.budget25` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Delete a pair and apply the exact 23-shift bound. In a strict violation this caps each of the twelve pair losses and constrains their sum, including the contribution of the deleted pair.

**Theorem 1.2 (Four independent directions with joint loss at most 27).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/LossBudgets.select_four25`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/LossBudgets.select_four25` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The greedy losses are ordered. Bounds on the cardinality of rank-one, rank-two and rank-three subspaces bound where each new independent direction can first occur. The deletion budget then bounds the sum of four selected losses.

**Theorem 1.3 (Five independent directions with joint loss at most 42).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/LossBudgets.select_five27`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/LossBudgets.select_five27` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At 27 shifts, deleting three pairs and applying the 21-shift bound constrains their joint loss. The rank of the chosen shifts provides five independent directions when their span has rank at least five, and the ordered budget bounds their joint loss.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/LossBudgets.budget25`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/LossBudgets.select_five27`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/LossBudgets.select_four25`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/Maximum](../JohnsonRaviTwentyTwoThree/Maximum.md)
