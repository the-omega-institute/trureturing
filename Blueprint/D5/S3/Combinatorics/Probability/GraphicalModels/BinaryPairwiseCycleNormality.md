# Constructive normality and floor optimum on binary cycle graphical margins

## Abstract

BinaryPairwiseCycleNormality

**Theorem 1.1 (Literal integer triple-table gluing).**

Lean statement: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleNormality.glue_integer_columns`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleNormality.glue_integer_columns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For two actual finite incidence columns P and B, all feasible integer new-column counts b, r, y obey four binary endpoint-box inequalities and four pair-overlap inequalities. An integer triple-overlap coefficient is chosen by its explicit interval, then four actual subsets of the four disjoint membership strata are selected and united. The resulting finite column C realizes its cardinality, intersection with B and intersection with P exactly.

**Theorem 1.2 (Integer endpoint elimination on a path).**

Lean statement: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleNormality.next_integer_predecessor`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleNormality.next_integer_predecessor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The reachable endpoint overlap interval of an integer binary path extends by an explicit max/min recurrence. Every integer in the successor range has an integer predecessor in the prior nonempty range, by resolving the six linear lower/upper inequalities. This proves the local integral elimination step without relying on a network-flow or normality oracle.

**Theorem 1.3 (Constructive finite integer path realization).**

Lean statement: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleNormality.realize_integer_path`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleNormality.realize_integer_path` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given integer vertex and adjacent overlap margins and their nonempty endpoint ranges, any prescribed integer endpoint value within the final range is realized by literal finite incidence columns on the common row carrier. The inductive proof combines the integer predecessor recurrence with the native triple-column gluing and preserves every earlier column and adjacent margin.

**Theorem 1.4 (Constructive normality of actual binary cycle graphical models).**

Lean statement: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleNormality.actual_cycle_full_margin_normality`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleNormality.actual_cycle_full_margin_normality` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every feasible nonnegative full real binary cycle table with integer total and pairwise margins has a nonnegative integer table realizing exactly the same singleton and all four actual edge marginal cells. The proof derives the endpoint step inequalities by termwise expansion of the real table, propagates the real endpoint ranges, closes the path using the integer final edge overlap, and builds an integer incidence table. This is the cycle case of the normality bridge required by the written Sullivant upper-gap proof; arbitrary K4-minor-free graph normality is not claimed here.

**Theorem 1.5 (Integer target-cell attainment by residual normality).**

Lean statement: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleNormality.actual_cycle_integer_target_attainment`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleNormality.actual_cycle_integer_target_attainment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any feasible real cycle table with integer margins and any natural k at most its real all-zero cell mass, removing k units of that cell keeps all singleton-ones and edge-11 masses unchanged while reducing total by k. The residual integer margins have a native constructed integer table, and restoring k zero rows gives an integer table of the original margins with all-zero mass at least k.

**Theorem 1.6 (Every arbitrary feasible cycle has integer optimum equal to floor of real optimum).**

Lean statement: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleNormality.actual_cycle_upper_real_integer_optima`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleNormality.actual_cycle_upper_real_integer_optima` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite real graphical margin polytope is proved closed and contained in a compact cube. For any supplied feasible real table with the integer margins, a real maximum exists; residual integer target attainment then constructs an integer maximum whose objective is exactly the floor of the real maximum. The full-actual-margins formulation is also proved independently. This closes the necessary integrality bridge for every cycle, including all arbitrary feasible margins. The explicit arbitrary-margin cut formula for the real maximum still needs cut-polytope sufficiency; the native sharp-attainment family and termwise cut bounds are in companion modules. No claim is made about general graphs, cactus lower optimization or sequential prefixes.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleNormality.actual_cycle_full_margin_normality`
- Truth anchor: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleNormality.actual_cycle_integer_target_attainment`
- Truth anchor: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleNormality.actual_cycle_upper_real_integer_optima`
- Truth anchor: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleNormality.glue_integer_columns`
- Truth anchor: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleNormality.next_integer_predecessor`
- Truth anchor: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleNormality.realize_integer_path`
- Dependency: [D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleGap](BinaryPairwiseCycleGap.md)
