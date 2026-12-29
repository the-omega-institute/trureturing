# Real axis labels and grouped scores

## Abstract

A common vector of real axis labels realizes exactly the feasible grouped thresholds.

**Theorem 1.1 (The same feasible thresholds).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/RealAxisScores.real_score_iff_axis_labels`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/RealAxisScores.real_score_iff_axis_labels` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take any finite cover on a finite set of axes and a nonempty listing that contains each row, allowing repetitions. At any natural radius a real threshold is feasible in the grouped count box exactly when one vector of real axis labels meets that threshold on every cover row. Each axis label lies between the radius modulo two and the radius.

For the reverse implication, sum the axis labels over each occupied membership pattern. The sum lies between the two endpoint labels times the number of axes in that pattern. Subtract the lower endpoint sum and divide by two to obtain the grouped count. The identity between the two endpoints and the grouped capacity gives the count bounds. Every listed row has a common sign on axes of the same pattern, so the grouped counts preserve its score.

For the forward implication, give each axis the average label of its occupied pattern and use the complete listing to recover the threshold on every cover row. The correspondence also holds with no axes or at radius zero. It concerns the real scores used in the discrepancy, leaving the parity-grid comparison and uniform cutoff questions separate.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/RealAxisScores.real_score_iff_axis_labels`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/FourAxisOddRadiusOnset](FourAxisOddRadiusOnset.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalGroupedScore](../IntervalGroupedScore.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalRowFiber](../IntervalRowFiber.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/MembershipParityFill](../MembershipParityFill.md)
