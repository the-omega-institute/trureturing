# Upper bounds at twenty-five and twenty-seven shifts

## Abstract

Upper bounds at twenty-five and twenty-seven shifts

**Theorem 1.1 (Invariance of majority rounding).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/OddUpperBounds.majority_stable`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/OddUpperBounds.majority_stable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Majority rounding is invariant under shifts in the rounding subspace. A shift in that subspace leaves each coset and its occupancy unchanged.

**Theorem 1.2 (The 25-shift upper bound).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/OddUpperBounds.upper25`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/OddUpperBounds.upper25` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A greedy shift set contains zero and twelve opposite pairs. Rank three gives fibers of at most 27 sites. In rank four, choose four independent directions within the loss budget and apply the small-set bound to the minority in each fiber. In rank at least five, majority rounding leaves two small error sets. Its loss decomposition and residue subadditivity bound the full score.

**Theorem 1.3 (The 27-shift upper bound).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/OddUpperBounds.upper27`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/OddUpperBounds.upper27` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Rank three uses the square bound in each cube. Rank four counts the omitted shifts in each 81-site fiber. At rank at least five, the 21-shift bound after deletion of three pairs supplies the budget for majority rounding. The two resulting error sets satisfy the square score bound.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/OddUpperBounds.majority_stable`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/OddUpperBounds.upper25`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/OddUpperBounds.upper27`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/FiberOccupancy](FiberOccupancy.md)
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/LocalBounds](LocalBounds.md)
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/LossBudgets](LossBudgets.md)
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/Rounding](Rounding.md)
