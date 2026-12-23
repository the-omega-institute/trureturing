# Full and partial four-dimensional fibers

## Abstract

Full and partial four-dimensional fibers

**Theorem 1.1 (The upper bound at small cyclic distance).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/FiberReduction.upper_cyclic_distance_le_nine`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/FiberReduction.upper_cyclic_distance_le_nine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In dimension n ≥ 4, with exactly 23 shifts and occupancy below 3^n, the proposed value bounds the score whenever the cyclic distance of the occupancy modulo 27 is at most nine. A strict violation with original residue at least 14 is passed to the complement first, preserving cyclic distance. The normalized residue is then at most nine. The loss cap ensures that every chosen shift permutes the full 81-point fibers among themselves. Their union is invariant, so removing it leaves all losses along chosen shifts unchanged. The remaining mass is the normalized residue and its ordered pairs give the squared-cardinality bound.

**Theorem 1.2 (Localization at larger cyclic distance).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/FiberReduction.unique_large_fiber`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/FiberReduction.unique_large_fiber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a finite family of four-dimensional fibers and a profile row (s, r, q, f, low) with r > 9. Row membership gives 10 ≤ r ≤ 13, s in {7, 9, 11}, and q ≥ 6. Require that the summed sizes give r modulo 27, the summed spreads equal f, and the summed local horizontal bounds are at most H. The Fits premises are q + 1 ≤ min(cyclic distance of r, 9), f ≤ q, H ≤ (s − 1)q, and H + (23 − s)q + 2 ≤ the proposed 23-shift deficit. Exactly one fiber is partial, with r points or with 67 points when r = 13. Every other fiber is empty or full. The three slice sizes of the partial fiber can be permuted into a sorted triple in the allowed list of a marked row with the same s, r, q, f. Its spread equals the positive total spread f.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/FiberReduction.unique_large_fiber`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/FiberReduction.upper_cyclic_distance_le_nine`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/FiberCertificate](FiberCertificate.md)
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/TransverseProfiles](TransverseProfiles.md)
