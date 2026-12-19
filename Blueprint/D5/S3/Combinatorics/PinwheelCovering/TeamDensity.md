# One- and Two-Period Covering

## Abstract

One- and Two-Period Covering.

**Theorem 1.1 (Residue Cycling).**

Lean statement: `D5/S3/Combinatorics/PinwheelCovering/TeamDensity.cover_team`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PinwheelCovering/TeamDensity.cover_team` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonempty team covers the integer timeline when its common period is at most its size. The slot residue modulo the team size selects the agent.

**Theorem 1.2 (Relabeling a Schedule).**

Lean statement: `D5/S3/Combinatorics/PinwheelCovering/TeamDensity.cover_of_selection`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PinwheelCovering/TeamDensity.cover_of_selection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An injective map of agents transports a schedule when every image agent has period at most the period of its original agent. Agents outside the image need never be assigned.

**Theorem 1.3 (Adding a Constant-Period Team).**

Lean statement: `D5/S3/Combinatorics/PinwheelCovering/TeamDensity.density_sum_team`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PinwheelCovering/TeamDensity.density_sum_team` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Prepending x agents of period a adds x/a to the density.

**Theorem 1.4 (Splitting off the Smallest Team).**

Lean statement: `D5/S3/Combinatorics/PinwheelCovering/TeamDensity.exists_minimum_team`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PinwheelCovering/TeamDensity.exists_minimum_team` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A finite family with positive periods and positive density splits into a nonempty smallest-period team and a remaining family with strictly larger periods. The relabeling preserves periods, the distinct period count drops by one, and density is additive.

**Theorem 1.5 (Density One for Two Teams).**

Lean statement: `D5/S3/Combinatorics/PinwheelCovering/TeamDensity.cover_two_teams`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PinwheelCovering/TeamDensity.cover_two_teams` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two labeled teams with positive periods cover all slots when their total density is at least one. This includes empty teams and equal periods. A saturated team gives a residue schedule. Otherwise a balanced fold makes the other team large enough to cycle.

**Theorem 1.6 (Lifting Two Balanced Folds).**

Lean statement: `D5/S3/Combinatorics/PinwheelCovering/TeamDensity.cover_by_two_folds`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PinwheelCovering/TeamDensity.cover_by_two_folds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For two nonempty leading teams, either team can cover its calendar if saturated. When neither is saturated in its own calendar, a schedule for the twice-folded tail lifts through the second and then the first fold.

**Theorem 1.7 (Density One for Two Distinct Periods).**

Lean statement: `D5/S3/Combinatorics/PinwheelCovering/TeamDensity.cover_of_two_periods`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PinwheelCovering/TeamDensity.cover_of_two_periods` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Any finite family of positive periods taking at most two values covers all integer slots when its density is at least one.

## References

- Truth anchor: `D5/S3/Combinatorics/PinwheelCovering/TeamDensity.cover_by_two_folds`
- Truth anchor: `D5/S3/Combinatorics/PinwheelCovering/TeamDensity.cover_of_selection`
- Truth anchor: `D5/S3/Combinatorics/PinwheelCovering/TeamDensity.cover_of_two_periods`
- Truth anchor: `D5/S3/Combinatorics/PinwheelCovering/TeamDensity.cover_team`
- Truth anchor: `D5/S3/Combinatorics/PinwheelCovering/TeamDensity.cover_two_teams`
- Truth anchor: `D5/S3/Combinatorics/PinwheelCovering/TeamDensity.density_sum_team`
- Truth anchor: `D5/S3/Combinatorics/PinwheelCovering/TeamDensity.exists_minimum_team`
- Dependency: [D5/S3/Combinatorics/PinwheelCovering/FoldedDensity](FoldedDensity.md)
