# Exact saturation scales of sparse categorical margins

## Abstract

MarginalScaleHoles

**Theorem 1.1 (Mass of the cyclic count table).**

Lean statement: `D5/S3/Combinatorics/Probability/MarginalScaleHoles.total_table`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/MarginalScaleHoles.total_table` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For two equal-length alternating cycles, each local matching pair has sum m. The literal hidden-cell mass is twice the cycle half-length times m, independently of the signed allocation.

**Theorem 1.2 (A strictly positive multiple of the target).**

Lean statement: `D5/S3/Combinatorics/Probability/MarginalScaleHoles.strictly_positive_multiple`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/MarginalScaleHoles.strictly_positive_multiple` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The binary third margin counts all positive matching edges of one cycle and all but one of the other. At scale twice l plus one, assigning one count to each positive matching edge makes every hidden-cell count strictly positive and realizes the target.

**Theorem 1.3 (Exact numerical semigroup of feasible scales).**

Lean statement: `D5/S3/Combinatorics/Probability/MarginalScaleHoles.scaled_feasible_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/MarginalScaleHoles.scaled_feasible_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Uniform first and second margins force one constant positive matching count per cycle. The remaining binary margin is exactly the sum of l times one count and l plus one times the other. Nonnegative integral feasibility is therefore equivalent to membership in that two-generator numerical semigroup, including scale zero.

**Theorem 1.4 (A lattice-cone hole of exact least saturation scale).**

Lean statement: `D5/S3/Combinatorics/Probability/MarginalScaleHoles.exact_hole`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/MarginalScaleHoles.exact_hole` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The unit target lies in the lattice of the actual incidence columns by a signed integer table. A positive multiple admits a strictly positive table, so the unit target also lies in the real nonnegative cone. No positive integer scale below l is feasible, while scale l is attained. Thus the least scaling needed for this genuine lattice-cone hole grows without bound as l grows.

The broader edge-disjoint-cycle cactus normality criterion and sharp common multiplier by the exponents of independent-column lattice quotients are written-level results, not claims of the Lean declarations. Numerical-semigroup conductor and gap count follow by elementary division; their explicit formulas are likewise not separately formalized here.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/MarginalScaleHoles.exact_hole`
- Truth anchor: `D5/S3/Combinatorics/Probability/MarginalScaleHoles.scaled_feasible_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/MarginalScaleHoles.strictly_positive_multiple`
- Truth anchor: `D5/S3/Combinatorics/Probability/MarginalScaleHoles.total_table`
- Dependency: [D5/S3/Combinatorics/Probability/FixedAlphabetMarkov](FixedAlphabetMarkov.md)
