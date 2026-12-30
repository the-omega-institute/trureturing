# Connected series matrices attain the universal positive box conductor in every rank

## Abstract

CategoricalSeriesConductor

The original sharp rank-one matrix is extended by a genuine series constraint with a copied coordinate, not a disconnected identity block. Exact Laplace expansion proves that the largest absolute full-row determinant is unchanged, and literal scaled box feasibility is equivalent in both directions when the new target is zero. Iterating gives connected integer matrices onto their own target lattice at every positive rank and every positive nullity with largest full minor equal to the larger consecutive coefficient. Each has a strict positive real unit-box witness at its signed integer target, all integral scales at and above the positive conductor, and an infeasible immediately preceding positive scale. This is the arbitrary-rank intrinsic matrix sharpness theorem; the full unreduced categorical image lattice determinant transport is a separate result.

**Theorem 1.1 (New literal series equation).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.series_extend_first`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.series_extend_first` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The added first row measures the copied coordinate minus its selected original coordinate exactly.

**Theorem 1.2 (Every original row preserved).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.series_extend_old`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.series_extend_old` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The remaining matrix rows ignore the added coordinate and equal the original matrix observations.

**Theorem 1.3 (Integral surjectivity survives series extension).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.series_extend_surjective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.series_extend_surjective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

First solve the old target, then choose the copied coordinate to match the added target difference.

**Theorem 1.4 (No new larger full determinant).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.series_extend_full_minor_cap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.series_extend_full_minor_cap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an injective full column selection expand along the new first row. If the new column is present all other cofactors vanish because they retain a zero column below that row. Otherwise at most the selected original column contributes. Repeated selections have zero determinant.

**Theorem 1.5 (Every original full determinant retained exactly).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.series_extend_full_minor_attainment`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.series_extend_full_minor_attainment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Selecting the new column first gives the original full determinant by Laplace expansion.

**Theorem 1.6 (Exact scaled box equivalence).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.series_extend_scaled_box_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.series_extend_scaled_box_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the zero series target the added coordinate equals the selected original coordinate; its cap is copied, so every original feasibility status is preserved in both directions.

**Theorem 1.7 (Strict positive real witness extends).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.series_extend_strict_real`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.series_extend_strict_real` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The added coordinate copies the selected strict real coordinate and its cap, and old margins are unchanged.

**Theorem 1.8 (All positive ranks with fixed original nullity).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.rankSeries_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.rankSeries_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

After p series steps the row count is p plus one, with the original positive nullity k plus one.

**Theorem 1.9 (Every iterated matrix onto its own coordinate lattice).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.rankSeries_surjective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.rankSeries_surjective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Induction reuses the exact integral series extension.

**Theorem 1.10 (Uniform exact determinant cap for all ranks).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.rankSeries_full_minor_cap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.rankSeries_full_minor_cap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Induction on series steps preserves the same full-minor bound of the original sharp row.

**Theorem 1.11 (Original maximal determinant still attained).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.rankSeries_exact_minor`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.rankSeries_exact_minor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At every rank a full minor attains the larger consecutive coefficient.

**Theorem 1.12 (Strict positive real unit-box target at every rank).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.rankSeries_strict_real`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.rankSeries_strict_real` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The signed integral target consists of the original target one and the added zero series constraints; all strict real witness coordinates persist.

**Theorem 1.13 (Every scale retains the original rank-one status).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.rankSeries_box_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.rankSeries_box_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Bounded integral feasibility of the iterated system is equivalent to bounded feasibility of the original row.

**Theorem 1.14 (Exact upper conductor at every positive rank and nullity).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.rankSeries_conductor`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.rankSeries_conductor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All integral scales at or above the consecutive-coin conductor are realized.

**Theorem 1.15 (Last-gap obstruction at every positive rank and nullity).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.rankSeries_last_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.rankSeries_last_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The immediately preceding positive scale remains infeasible in the unit-cap integer box.

**Theorem 1.16 (Connected series family, not disconnected padding).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.rankSeries_connected`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.rankSeries_connected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A column link is sharing a nonzero matrix row. Old links survive and the new column links to the selected old one, giving actual column-incidence connectedness at every rank.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.rankSeries_box_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.rankSeries_card`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.rankSeries_conductor`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.rankSeries_connected`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.rankSeries_exact_minor`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.rankSeries_full_minor_cap`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.rankSeries_last_gap`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.rankSeries_strict_real`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.rankSeries_surjective`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.series_extend_first`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.series_extend_full_minor_attainment`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.series_extend_full_minor_cap`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.series_extend_old`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.series_extend_scaled_box_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.series_extend_strict_real`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalSeriesConductor.series_extend_surjective`
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalSharpConductor](CategoricalSharpConductor.md)
