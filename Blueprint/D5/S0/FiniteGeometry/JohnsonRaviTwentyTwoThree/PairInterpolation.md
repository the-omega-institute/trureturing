# Opposite-pair interpolation for the shift maximum

## Abstract

Opposite-pair interpolation for the shift maximum

**Theorem 1.1 (Loss of a direction in a strict violation).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/PairInterpolation.directional_cap`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/PairInterpolation.directional_cap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In dimension n ≥ 4 with occupancy below 3^n, take a greedy 11-pair set whose score strictly exceeds the proposed 23-shift maximum. Its score plus the proposed deficit is at least 23 times the occupancy plus two because both deficits are even. Deleting an opposite pair and applying the 21-shift bound gives loss + 1 ≤ min(cyclic distance of the occupancy modulo 27, 9) for every selected shift.

**Theorem 1.2 (The twenty-two-shift maximum from the odd bounds).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/PairInterpolation.result_twentytwo_of_twentythree_upper`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/PairInterpolation.result_twentytwo_of_twentythree_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix n ≥ 4 and t < 3^n. Assume every pair with 23 shifts and occupancy t scores at most the proposed 23-shift value. At fixed B the greedy choices give nested maximizing sets of sizes 21, 22 and 23, including ties. Interpolating the two odd bounds gives the upper bound at 22. The initial-cube construction gives independent attainment, so the proposed 22-shift value is the greatest attainable score at occupancy t.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/PairInterpolation.directional_cap`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/PairInterpolation.result_twentytwo_of_twentythree_upper`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTwentyOneShiftMaximum](../JohnsonRaviTwentyOneShiftMaximum.md)
