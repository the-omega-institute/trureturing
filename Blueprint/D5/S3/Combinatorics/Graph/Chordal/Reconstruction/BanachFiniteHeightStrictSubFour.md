# The strict finite-height Banach gap

## Abstract

Rooted clique-tree height controls the reconstruction of skew gains in real Banach spaces.

**Theorem 1.1 (The three-halves bound).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/BanachFiniteHeightStrictSubFour.banach_finite_height_le_sub_four_three_halves`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/BanachFiniteHeightStrictSubFour.banach_finite_height_le_sub_four_three_halves` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite chordal graph with a rooted clique tree of height at most h, a skew gain with unit triangle curl admits a real normed-space potential whose residual cap is four minus the reciprocal of four times (three halves) to the h minus three.

Root each connected component at a vertex of minimum birth depth. Induction on breadth-first layers puts every predecessor outside layer zero in a strictly earlier birth bag. On the ancestor path of the current bag, candidate cohorts in successive layers form disjoint sets whose total size is at most h.

Each nonempty predecessor-cohort path contributes once to a counter. If the candidate counts are n₁, n₂, and so on, the counter is bounded by the sum of their initial products. The recurrence gives twice ((three halves) to the h minus one).

**Theorem 1.2 (The cube-root-three bound).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/BanachFiniteHeightStrictSubFour.banach_finite_height_le_sub_four_cube_root_three`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/BanachFiniteHeightStrictSubFour.banach_finite_height_le_sub_four_cube_root_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A second bound for every such gain is four minus the reciprocal of six times three to the h over three minus five. The same count works with the cube root of three and prefactor three.

**Theorem 1.3 (The joint strict cap).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/BanachFiniteHeightStrictSubFour.banach_finite_height_strict_lt_four`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/BanachFiniteHeightStrictSubFour.banach_finite_height_strict_lt_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The larger reciprocal gap gives one potential with the smaller residual cap. Both denominators are at least one.

The shadow clique and its common predecessor give two-edge sites of diameter at most two. Averaging gives horizontal cap three, and matching the sites of a common birth cohort gives cap one there.

Give a cohort represented by p mass proportional to one plus the path counter at p. Interpolate the original potential toward the average of neighboring potentials transported across the predecessor edges. On a vertical edge, the weight of the earlier endpoint's cohort pays for that endpoint's shift and leaves the uniform reciprocal improvement. Horizontal edges stay inside the cap by the total shift bound.

**Theorem 1.4 (The universal coefficient).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/BanachFiniteHeightStrictSubFour.banach_finite_height_coefficient_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/BanachFiniteHeightStrictSubFour.banach_finite_height_coefficient_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The supremum of strict finite obstruction thresholds satisfies the same joint bound. Every individual threshold is bounded by applying the potential theorem to the gain that witnesses it.

**Theorem 1.5 (Finite witnesses for the weighted periodic trace).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/BanachFiniteHeightStrictSubFour.banach_finite_height_periodic_band_ge_dwt`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/BanachFiniteHeightStrictSubFour.banach_finite_height_periodic_band_ge_dwt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive integers w and q with w(q+1) at most h, every strict threshold below the weighted trace ratio has a finite Banach witness. The numerator is (4w−2)q+3w−1 and the denominator is w(q+1)+1−1/w.

In each nonzero residue the first jump has mass 1/w. Gauge its signed order cochain by the terminal age so the smaller triangle budget also fits the edge budget of the finite realization. Full and final jumps retain mass one. The residue contributions telescope and the total cochain sum is zero at both common endpoints.

Use the rolling clique histories and their finite chain realization. Their prefix tree has rooted height at most w(q+1). Refine the finite history parameters until the localization error lies inside the prescribed strict margin.

**Theorem 1.6 (The periodic ratios bound the coefficient).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/BanachFiniteHeightStrictSubFour.weighted_periodic_band_ratio_le_banach_coefficient`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/BanachFiniteHeightStrictSubFour.weighted_periodic_band_ratio_le_banach_coefficient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Strict witnesses for every smaller threshold imply the closed lower bound on the supremum.

**Theorem 1.7 (An explicit height-dependent gap).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/BanachFiniteHeightStrictSubFour.banach_finite_height_gap_le_two_sqrt_two`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/BanachFiniteHeightStrictSubFour.banach_finite_height_gap_le_two_sqrt_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For h at least eight, set w to the floor of the square root of 2h and q to the floor of h/w minus one. The gap from four is at most 2/w+(w+5)/(h−w+1).

**Theorem 1.8 (The normalized asymptotic estimate).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/BanachFiniteHeightStrictSubFour.banach_finite_height_gap_eventually_lt`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/BanachFiniteHeightStrictSubFour.banach_finite_height_gap_eventually_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every positive tolerance, the normalized gap is eventually below twice the square root of two plus that tolerance. The arithmetic–geometric mean inequality gives the matching coefficient within the weighted periodic family.

**Theorem 1.9 (Sharpness for the periodic family).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/BanachFiniteHeightStrictSubFour.weighted_periodic_band_asymptotic_sharp`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/BanachFiniteHeightStrictSubFour.weighted_periodic_band_asymptotic_sharp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every admissible pair has an asymptotic normalized gap at least twice the square root of two. At every sufficiently large height the floor choice has a normalized gap within any positive tolerance of that value.

**Theorem 1.10 (The one-cohort cap).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/BanachFiniteHeightStrictSubFour.banach_single_cohort_retention_le_two`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/BanachFiniteHeightStrictSubFour.banach_single_cohort_retention_le_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If each birth separator lies in a single earlier birth cohort, a common pivot in that separator gives within-cohort cap one by a triangle. The earlier cohort residual plus one triangle gives cap two on every entering edge, at arbitrary height.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/BanachFiniteHeightStrictSubFour.banach_finite_height_coefficient_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/BanachFiniteHeightStrictSubFour.banach_finite_height_gap_eventually_lt`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/BanachFiniteHeightStrictSubFour.banach_finite_height_gap_le_two_sqrt_two`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/BanachFiniteHeightStrictSubFour.banach_finite_height_le_sub_four_cube_root_three`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/BanachFiniteHeightStrictSubFour.banach_finite_height_le_sub_four_three_halves`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/BanachFiniteHeightStrictSubFour.banach_finite_height_periodic_band_ge_dwt`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/BanachFiniteHeightStrictSubFour.banach_finite_height_strict_lt_four`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/BanachFiniteHeightStrictSubFour.banach_single_cohort_retention_le_two`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/BanachFiniteHeightStrictSubFour.weighted_periodic_band_asymptotic_sharp`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/BanachFiniteHeightStrictSubFour.weighted_periodic_band_ratio_le_banach_coefficient`
- Dependency: [D5/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/BreadthFirstSites](FiniteHeight/BreadthFirstSites.md)
- Dependency: [D5/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/PeriodicBandRealization](FiniteHeight/PeriodicBandRealization.md)
