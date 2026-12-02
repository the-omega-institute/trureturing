# Transverse cube-fiber accounting

## Abstract

Transverse cube-fiber accounting

**Theorem 1.1 (Deficits across affine four-dimensional fibers).**

$$x$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTransverseCubeFibers.with_transverse_cube_fibers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Identify a rank-three span with the ternary cube and adjoin an independent direction. A complementary subspace indexes the affine four-dimensional fibers. Horizontal shifts preserve each of the three cube slices, so their deficits sum across fibers and each directional deficit is bounded by the departing shift deficit. The departing shift cyclically permutes the slices. Its overlap is bounded by the sum of pairwise minima, which makes the slice spread a lower bound for its deficit.

**Theorem 1.2 (The exceptional seven-shift fiber).**

$$x$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTransverseCubeFibers.seven_exceptional_horizontal_deficit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The seven shifts are zero and three opposite coordinate pairs. At occupancies zero, three and three, saturation of the ordinary deficit bound would force both nonempty slices to attain their score bounds. Each saturated slice supports at most one direction, while the cap of four requires overlap in all three directions. Complementing the fiber handles occupancies twenty-four, twenty-four and twenty-seven.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTransverseCubeFibers.seven_exceptional_horizontal_deficit`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTransverseCubeFibers.with_transverse_cube_fibers`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviSeventeenCertificate](JohnsonRaviSeventeenCertificate.md)
