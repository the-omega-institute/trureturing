# Real thresholds on a generating subcover

## Abstract

A generating subcover preserves the entire grouped real threshold set.

**Theorem 1.1 (Preservation of real threshold feasibility).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/RealGeneratingSubcover.real_scores_generating_subcover`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/RealGeneratingSubcover.real_scores_generating_subcover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a finite cover and a subcover such that each original row contains a retained row. Choose a nonempty, complete listing for each cover, allowing repetitions. At any natural radius, both covers have the same set of feasible real thresholds, using each cover's own membership groups.

The real axis-label correspondence puts both covers' constraints on the same axis-label box. From the original cover, keep the same labels and retain its inequalities for the subcover. In the other direction, choose a retained row contained in each original row and transfer its lower bound. Enlarging the retained row changes each added axis's contribution from minus its label to plus its label. All labels are nonnegative, so the score can only increase.

The argument includes zero axes and zero radius. The threshold equivalence concerns real feasibility. Grid parity and the conditions on changes in a one-exception row order require separate arguments.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/RealGeneratingSubcover.real_scores_generating_subcover`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/FourAxisOddRadiusOnset](FourAxisOddRadiusOnset.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/RealAxisScores](RealAxisScores.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalGroupedScore](../IntervalGroupedScore.md)
