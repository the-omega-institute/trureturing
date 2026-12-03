# An adaptive lower bound for joint recovery

## Abstract

Fewer readings than cells leave local ambiguity for a positive table with a common offset.

**Definition 1.1 (Exact adaptive transcript).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/AdaptiveOffsetBudget.transcript`

*Formalization.* `D5/S3/Geometry/ProbabilityTransport/AdaptiveOffsetBudget.transcript` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The history starts empty. The policy chooses the next real command from the current list of readings. At the common offset, the command supplies a coefficient for every cell. Append their dot product with the table.

**Theorem 1.2 (Local ambiguity with fewer readings than cells).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/AdaptiveOffsetBudget.adaptive_transcript_collision`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/AdaptiveOffsetBudget.adaptive_transcript_collision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a strictly positive finite table of total mass one and an offset in a closed interval centered at zero with positive radius. Use fewer exact readings than there are cells. If the budget is exactly one fewer than the number of cells, require that each cell coefficient at each chosen command be continuous at the starting offset. The policy may depend arbitrarily on the history.

For every positive tolerance there is a distinct table and offset pair with the identical ordered history. The new table is strictly positive with mass one, the new offset lies in the same interval, and the offset difference and each cell difference are strictly below the tolerance. The result includes both interval endpoints and the empty history.

Use the coefficient rows for the commands on the starting history and append the mass constraint. Complete the resulting matrix to a square matrix with zero rows. Any zero row makes the matrix singular. If it is singular at the starting offset, perturb the table in a nonzero kernel direction while keeping the offset fixed. If it is invertible there, choose a nearby distinct offset within the interval and invert its matrix against the original right-hand side. Continuity preserves strict positivity and lets the new table approach the original table.

Both histories start empty. For each reading within the budget, the matching prefix forces the policy to choose the same command, and the corresponding row supplies the same reading.

For the clipped hyperbolic-sine mean, the coefficient of a cell is log two divided by the square root of two, times the hyperbolic sine of the positive part of its rate times effective time minus log two. Effective time is the command plus the common offset. For any real rate the coefficient is continuous in the offset, including at activation. Its dot product with the cell masses is the model mean.

For a nonempty family of distinct positive rates and a fixed positive radius, LateRateDelayStability.exists_late_uniform_stable_schedule gives one late command per cell. Its stability bound at zero mean discrepancy gives identification. The minimum exact budget in the abstract model therefore equals the number of cells.

For at least two cells, the late design spans at least one unit. The physical first-prime window has length log three minus log two, less than one unit. A single command still needs an admissible time. The minimum budget within the window and the number of trials needed to estimate the means remain open.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/AdaptiveOffsetBudget.adaptive_transcript_collision`
- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/AdaptiveOffsetBudget.transcript`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/ThreeClockDelay](ThreeClockDelay.md)
