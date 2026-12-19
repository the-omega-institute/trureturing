# Exact total-variation plateaus for three-sample urn mixtures

## Abstract

Exact total-variation plateaus for three-sample urn mixtures

**Theorem 1.1 (The three-sample optimum has arbitrarily large consecutive plateaus).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnThreeSamplePlateaus.unbounded_unique_tv_plateaus`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnThreeSamplePlateaus.unbounded_unique_tv_plateaus` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal normalized hypergeometric rows admit a factored dual certificate. Uniform deletion constructs the same unique optimal observed count law at both consecutive sizes on the Pell orbit, for finite mixtures with rational weights.

**Theorem 1.2 (The observed law identifies every ambient weight on the exposed face).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnThreeSamplePlateaus.exposed_mixture_identifiable`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnThreeSamplePlateaus.exposed_mixture_identifiable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Only occupancy counts zero and the adjacent face endpoints can carry positive mass. An exact positive minor recovers all three normalized weights from the observed law, including the zero-weight knot boundary.

**Theorem 1.3 (The urn chord's integer knots lie on exactly four even-unit rays).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnThreeSamplePlateaus.knot_iff_four_rays`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnThreeSamplePlateaus.knot_iff_four_rays` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Integer descent and a bounded seed check classify all arithmetic knot parameters. The arithmetic classification includes the zero seed. An ambient population supporting three draws has size at least three.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnThreeSamplePlateaus.exposed_mixture_identifiable`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnThreeSamplePlateaus.knot_iff_four_rays`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnThreeSamplePlateaus.unbounded_unique_tv_plateaus`
- Dependency: [D5/S3/Analytic/SeriesInequalities/OriginalRingEnvelopeScale](../../Analytic/SeriesInequalities/OriginalRingEnvelopeScale.md)
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/UrnStrictConvexity](UrnStrictConvexity.md)
