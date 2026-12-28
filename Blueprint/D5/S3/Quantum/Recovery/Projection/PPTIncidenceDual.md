# Physical incidence dual bounds and PPT contact obstruction

## Abstract

PPTIncidenceDual

**Theorem 1.1 (Product moment PPT).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.product_ppt`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.product_ppt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every real product-vector test gives a positive-semidefinite moment pair with exact diagonal and pair-product relations.

**Theorem 1.2 (PPT implies actual gate).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.ppt_implies_actual_gate`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.ppt_implies_actual_gate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Acceptance of all real PPT moment pairs implies the imported IncidenceRecoveryCone rowProbability for every probability pair on an arbitrary finite label type.

**Theorem 1.3 (Explicit contact PPT pair).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.contact_pair_ppt`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.contact_pair_ppt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a strictly positive shifted matrix and nonnegative amplitudes, the explicit reciprocal-square-root contact pair satisfies the real PPT moment relations.

**Theorem 1.4 (Exact contact defect identity).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.contact_defect_identity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.contact_defect_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The energy of that contact pair equals the imported actual rowQuartic minus half the ordered-pair sum of squared square-root-flow differences.

**Theorem 1.5 (PPT contact stability).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.ppt_contact_stability`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.ppt_contact_stability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

PPT acceptance forces the nonnegative square-root flow defect to be at most the actual homogeneous quartic residual.

**Theorem 1.6 (Strict contact rejects PPT).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.strict_contact_not_ppt`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.strict_contact_not_ppt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A zero actual quartic contact with an unequal directed square-root-flow pair excludes the real PPT row gate.

**Theorem 1.7 (Oriented deficit pair identity).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.oriented_deficit_pair`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.oriented_deficit_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For one chosen orientation of a pair, the rank-two moment pair-product difference has the exact scalar factorization used by the obstruction.

**Theorem 1.8 (Arbitrary-size rank-two PPT certificate).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.rankTwo_ppt`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.rankTwo_ppt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the explicit orientation and parameter inequalities, the rank-two real moment construction satisfies PSD, diagonal, nonnegativity and pair-product PPT conditions for any finite label type.

**Theorem 1.9 (Positive diagonal moment filter).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.filter_ppt`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.filter_ppt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The positive diagonal ratio filter preserves the real PPT moment relations, with unchanged diagonal-block matrix.

**Theorem 1.10 (Quantitative physical PPT obstruction).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.quantitative_ppt_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.quantitative_ppt_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The arbitrary-size rank-two certificate converts fixed gauge column-cap and floor inequalities into an explicit affine lower bound on allowed loss displacement under real PPT acceptance.

**Theorem 1.11 (Physical allocation dual bound).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.allocation_dual_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.allocation_dual_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For arbitrary finite rows and sources, route-moment domination by nonnegative source prices and literal column caps gives the exact summed weak dual bound.

**Theorem 1.12 (Multiple-row PPT weak dual).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.global_ppt_dual_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.global_ppt_dual_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The normalized finite PPT moment family and source prices give a rigorous weak lower bound on the loss for every candidate satisfying all real PPT row gates.

**Theorem 1.13 (Multiple-row product-law weak dual).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.global_product_law_dual_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.global_product_law_dual_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every finite weighted family of actual rowProbability tests yields the stated physical source-budget weak lower bound; no strong minimax formalization is asserted.

**Theorem 1.14 (Exact literal interval bounds).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.literal_ppt_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.literal_ppt_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At the actual protected three-cap root bracket, the canonical quadratic is below minus three over one hundred thousand and the oriented floor term below two fifths.

**Theorem 1.15 (Literal strict PPT loss gap).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.literal_ppt_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.literal_ppt_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the protected root, every nonnegative candidate matrix with the actual three-cap constraints and the real PPT row gate must increase loss by strictly more than one over ten billion.

**Theorem 1.16 (Actual root with uniform PPT gap).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.literal_actual_with_ppt_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.literal_actual_with_ppt_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The protected exact root has a nonnegative cap-attaining matrix satisfying actual rowProbability, while every PPT-accepted candidate in the stated physical loss domain has the strict rational loss gap.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.allocation_dual_bound`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.contact_defect_identity`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.contact_pair_ppt`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.filter_ppt`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.global_ppt_dual_lower`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.global_product_law_dual_lower`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.literal_actual_with_ppt_gap`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.literal_ppt_bounds`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.literal_ppt_gap`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.oriented_deficit_pair`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.ppt_contact_stability`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.ppt_implies_actual_gate`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.product_ppt`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.quantitative_ppt_obstruction`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.rankTwo_ppt`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/PPTIncidenceDual.strict_contact_not_ppt`
- Dependency: [D5/S3/Quantum/Recovery/Projection/LiteralDirectedRoot](LiteralDirectedRoot.md)
