# Local score bounds for twenty-five and twenty-seven shifts

## Abstract

Local score bounds for twenty-five and twenty-seven shifts

**Theorem 1.1 (Twenty-five shifts on at most 27 occupied sites).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/LocalBounds.twentyfive_small_occupancy_upper`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/LocalBounds.twentyfive_small_occupancy_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Ten sites determine at least 27 differences in a ternary vector space. For an opposite-symmetric set of 25 shifts containing zero, the graph of allowed differences is therefore free of ten-cliques. Turán's bound gives the local triple estimate.

**Theorem 1.2 (Twenty-seven shifts in a rank-four fiber).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/LocalBounds.twentyseven_rankFour_residue_upper`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/LocalBounds.twentyseven_rankFour_residue_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For 0<|B|<81, this is the upper bound from Johnson–Ravi, arXiv:2611.37848v1, Theorem 4.2 at N=81 and s=N/3=27. There are 81 shifts in the fiber and 54 are omitted. Count the union of two and of three translates to bound each omitted overlap. The resulting expression reduces to the stated residue bound at all occupancies from zero through 81.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/LocalBounds.twentyfive_small_occupancy_upper`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/LocalBounds.twentyseven_rankFour_residue_upper`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviElevenShiftMaximum](../JohnsonRaviElevenShiftMaximum.md)
