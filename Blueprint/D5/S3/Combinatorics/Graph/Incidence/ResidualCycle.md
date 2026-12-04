# The residual cycle law of edge-block contraction

## Abstract

Residual incidence after dropping an arbitrary edge block is literal contraction, and all nonempty fibres are equinumerous.

**Theorem 1.1 (Construct the missing incidence from component roots).**

Lean statement: `D5/S3/Combinatorics/Graph/Incidence/ResidualCycle.componentBalance_iff_edgeSpan`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Incidence/ResidualCycle.componentBalance_iff_edgeSpan` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Route differences telescope along the dropped edges. Every vector with zero sum in each component is an explicit root-difference linear combination, giving the reverse implication without simple-graph assumptions.

**Theorem 1.2 (Project the zero boundary onto literal contracted endpoints).**

Lean statement: `D5/S3/Combinatorics/Graph/Incidence/ResidualCycle.contraction_residual_law`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Incidence/ResidualCycle.contraction_residual_law` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The surviving vector lifts precisely when its incidence vanishes in the graph with contracted endpoints, keeping loops and parallel slots literal. A lift translates the dropped-edge cycle kernel onto its fibre, so finite uniform cycle data push forward uniformly. The physical Bell row and surface Pfaffian algorithm are not part of the Lean statement.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Incidence/ResidualCycle.componentBalance_iff_edgeSpan`
- Truth anchor: `D5/S3/Combinatorics/Graph/Incidence/ResidualCycle.contraction_residual_law`
