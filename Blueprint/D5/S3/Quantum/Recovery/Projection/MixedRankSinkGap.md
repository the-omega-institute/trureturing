# Full physical incidence cone obstruction at a relaxed tight sink

## Abstract

Quantitative mixed-rank receiving gap

**Theorem 1.1 (Exact coordinate stability of a nonnegative diagonal-minus-rank-one form).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/MixedRankSinkGap.diagonal_form_coordinate_stability`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/MixedRankSinkGap.diagonal_form_coordinate_stability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A globally nonnegative finite diagonal-minus-rank-one quadratic form has a coordinate derivative whose squared half-linear coefficient is bounded by its present defect times the coordinate quadratic coefficient. The proof expands arbitrary real coordinate perturbations and uses the exact discriminant inequality, including vanishing quadratic coefficient.

**Theorem 1.2 (Full actual probability-pair gate yields coordinate PSD stability).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/MixedRankSinkGap.actual_row_coordinate_stability`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/MixedRankSinkGap.actual_row_coordinate_stability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The protected homogeneous quartic equivalence at fixed square-root input probability gives nonnegativity on every real second vector. At any normalized p and q, the resulting defect is nonnegative and the exact receiving-coordinate derivative square is bounded by full gate defect times its diagonal residue. The proof does not require a differentiable optimizer or every coordinate nonzero.

**Theorem 1.3 (Literal lower-rank destination has positive route deficiency).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/MixedRankSinkGap.low_rank_route_deficiency`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/MixedRankSinkGap.low_rank_route_deficiency` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When a destination branch rank is strictly below the receiving group's maximum rank, the exact group-weighted test coefficient lies strictly below the source cost bound on every cross into that destination. The positive deficiency is the rank difference multiplied by the group test mass and divided by the reference dimension times the receiving-group normalization factor.

**Theorem 1.4 (Actual source slack controls all cross mass into a specified destination).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/MixedRankSinkGap.sink_source_slack_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/MixedRankSinkGap.sink_source_slack_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For arbitrary nonnegative original effective matrices and physical source cap inequalities, the gap between weighted cap and actual bilinear readout is nonnegative. Any positive destination-specific test deficiency bounds all its incoming off-diagonal contributions by that gap, allowing arbitrary other support, reverse and internal routes.

**Theorem 1.5 (Actual low-rank receiving denominator is bounded by own cap and defect).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/MixedRankSinkGap.sink_denominator_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/MixedRankSinkGap.sink_denominator_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The weighted source-slack bound and the exact own physical cost give an upper bound on the actual receiving denominator. The entire contribution of other sources is quantified by the source slack divided by the route deficiency and physical cross factor.

**Theorem 1.6 (Uniform quantitative full-gate gap at a deficient receiving destination).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/MixedRankSinkGap.quantitative_physical_sink_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/MixedRankSinkGap.quantitative_physical_sink_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For arbitrary finite actual positive-branch-form costs, a fixed tight relaxed pair certificate, growing source caps and a positive destination deficiency force a linear-plus-square-root lower bound on the actual loss displacement. The theorem combines exact source slack, actual homogeneous quartic stability and the low-rank denominator cap. It tests every probability pair and does not impose the relaxed route support on the actual competitor.

**Theorem 1.7 (A positive certificate margin gives an explicit positive loss displacement).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/MixedRankSinkGap.explicit_positive_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/MixedRankSinkGap.explicit_positive_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A positive left-side margin bounded by a linear and square-root function of nonnegative displacement imposes the displayed minimum of two explicit positive bounds, without numerical root computation or an existential compactness argument.

**Theorem 1.8 (Literal three-distinct-rank receiver cannot attain the relaxed threshold).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/MixedRankSinkGap.literal_mixed_sink_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/MixedRankSinkGap.literal_mixed_sink_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With actual branching (2,1,3) at reference dimension three, no private commitment for the first source and five unit private singleton rows each for the second and third, the exact mixed-receiver relaxed root is (253 plus square root of 61881) divided by 532. Every arbitrary actual feasible effective matrix must have loss strictly greater than that root plus one five-millionth. The fixed normalized p and q, root equality, physical source budget, rank deficiency and square-root stability are checked exactly. The unrestricted optimum beyond this positive lower gap and arbitrary joint CPTP correspondence are not claimed by this native result.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/Projection/MixedRankSinkGap.actual_row_coordinate_stability`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/MixedRankSinkGap.diagonal_form_coordinate_stability`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/MixedRankSinkGap.explicit_positive_gap`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/MixedRankSinkGap.literal_mixed_sink_gap`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/MixedRankSinkGap.low_rank_route_deficiency`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/MixedRankSinkGap.quantitative_physical_sink_gap`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/MixedRankSinkGap.sink_denominator_upper`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/MixedRankSinkGap.sink_source_slack_bound`
- Dependency: [D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone](IncidenceRecoveryCone.md)
