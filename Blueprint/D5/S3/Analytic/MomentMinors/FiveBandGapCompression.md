# Gap compression for five-band probe positivity

## Abstract

Five-band probe positivity can be tested on lattice words without isolated unit gaps.

**Definition 1.1 (Successive gap).**

Lean statement: `D5/S3/Analytic/MomentMinors/FiveBandGapCompression.successiveGap`

*Formalization.* `D5/S3/Analytic/MomentMinors/FiveBandGapCompression.successiveGap` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Read the difference to the next site, and take zero past the last site.

**Definition 1.2 (An adjacent pair of unit gaps).**

Lean statement: `D5/S3/Analytic/MomentMinors/FiveBandGapCompression.belongsToUnitPair`

*Formalization.* `D5/S3/Analytic/MomentMinors/FiveBandGapCompression.belongsToUnitPair` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The given gap and at least one existing neighbor are both one.

**Theorem 1.3 (A reduced test for every probe count).**

Lean statement: `D5/S3/Analytic/MomentMinors/FiveBandGapCompression.all_probes_posSemidef_iff_no_isolated_unit_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/MomentMinors/FiveBandGapCompression.all_probes_posSemidef_iff_no_isolated_unit_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a positive probe count n, a period L > 0, and a complex square-integrable generator of positive squared norm supported almost everywhere in an interval of width less than L. The central band is 1 and the first and second pairs of bands have real coefficients −x and −r with 0 ≤ x ≤ r. Positivity at all real n-probe tuples is equivalent to positivity at all increasing integer patterns starting at zero with gaps in {1,2} and every unit gap adjacent to another unit gap.

Retain the members of every neighboring pair of unit gaps and replace the other gaps by two. Over one gap this can raise the weight from x to r or from zero to r. Over two gaps the only possible nonzero original entry comes from a pair of unit gaps, which is retained. Larger intervals contribute zero. The resulting matrix B subtracted from the identity dominates the original A entry by entry.

Test the larger section on the vector of coordinate moduli of any complex test vector. The real part of the quadratic form for I−A is bounded below by the quadratic form for I−B on those moduli. This transfers positivity even at a singular section and gives the universal real-probe criterion by the bounded lattice equivalence.

## References

- Truth anchor: `D5/S3/Analytic/MomentMinors/FiveBandGapCompression.all_probes_posSemidef_iff_no_isolated_unit_gap`
- Truth anchor: `D5/S3/Analytic/MomentMinors/FiveBandGapCompression.belongsToUnitPair`
- Truth anchor: `D5/S3/Analytic/MomentMinors/FiveBandGapCompression.successiveGap`
- Dependency: [D5/S3/Analytic/MomentMinors/FiveBandFourProbeSharpSymbol](FiveBandFourProbeSharpSymbol.md)
