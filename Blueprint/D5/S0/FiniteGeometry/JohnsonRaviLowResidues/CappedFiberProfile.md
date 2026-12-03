# Rank-four edit fibers under a directional loss cap

## Abstract

A rank-four occupancy bound when each basis direction has loss at most 21.

**Theorem 1.1 (Profile cost of majority edits).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/CappedFiberProfile.capped_edit_fiber_profile`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/CappedFiberProfile.capped_edit_fiber_profile` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take four independent shifts with directional loss on B at most 21 in each direction. Round B by majority in cosets of their span. Each coset contains at most 40 edits in total. Summed over all cosets and both edit signs, the capped profile costs at most the sum of the four original directional losses.

Each basis shift lies in the span and fixes the rounded set. Its original loss splits between the two edit signs, and each sign's directional loss adds over the cosets. All local losses are nonnegative, so each edit fiber inherits the cap on every basis direction.

Transport an edit fiber to the coordinate grid and place an axis of largest loss ℓ last. Write D for total basis loss, and a,b,c for the three slice sizes. Their spread is at most ℓ. The other axes cost at least Q=p₃(a)+p₃(b)+p₃(c), so D≥Q+ℓ and D≤4ℓ imply 3D≥4Q. The stronger of the old profile p₄(a+b+c), Q+spread, and ceil(4Q/3) is a lower bound for D. The certificate checks this bound on the 1,771 sorted triples of sum at most 40, each size at most 27 and spread at most 21. The resulting profile improves the old one at occupancies 22 through 35.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/CappedFiberProfile.capped_edit_fiber_profile`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/FiberOccupancy](../JohnsonRaviTwentyFourToTwentySeven/FiberOccupancy.md)
