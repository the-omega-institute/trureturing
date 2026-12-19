# Folding Pinwheel Covering Schedules

## Abstract

Balanced folding and a four-team covering family on the integer calendar.

**Definition 1.1 (Integer-Slot Schedule).**

Lean statement: `D5/S3/Combinatorics/PinwheelCovering/Folding.IsSchedule`

*Formalization.* `D5/S3/Combinatorics/PinwheelCovering/Folding.IsSchedule` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A schedule assigns one agent to every integer slot. If the same agent occupies s and t with s < t, its period must be at most t − s. Agents that share a period retain separate identities.

**Theorem 1.2 (Fold a Balanced Team).**

Lean statement: `D5/S3/Combinatorics/PinwheelCovering/Folding.fold_team`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PinwheelCovering/Folding.fold_team` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let x agents have common period a, where 0 < x < a, and let p be the period of a remaining agent. A schedule for all remaining agents with periods rounded up from p(a − x)/a extends to a schedule for the original instance. The first team takes the slots where the count floor(tx/a) increases, and the remaining agents use the complementary count as their residual slot index. The proof checks the rank and gap inequalities at both endpoints of the occupied intervals. This is the balanced fold of Jalan, Lemma 5.1, on integer slots. https://arxiv.org/pdf/2612.00099v1#page=4

**Theorem 1.3 (Fill the Thirteen-Slot Residual Calendar).**

Lean statement: `D5/S3/Combinatorics/PinwheelCovering/Folding.cover_kernel`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PinwheelCovering/Folding.cover_kernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The team word ABBABCBABBABR repeats every thirteen slots. A has one agent of period 3, B has three agents of period 5, and C has one agent of period 7. B assignments cycle through the agents across block boundaries. The complete assignment of A, B and C repeats after thirty-nine slots, and checking shorter gaps than each required period over these phases certifies their separation. R consists of the slots 13j + 12 for all integers j. Any schedule with remaining periods rounded up after division by 13 fills these R slots.

**Theorem 1.4 (A Four-Team Family at Density 139/120).**

Lean statement: `D5/S3/Combinatorics/PinwheelCovering/Folding.cover_kernel_fourth`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PinwheelCovering/Folding.cover_kernel_fourth` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Add z agents of a common positive period p to the three fixed teams. If the total density is at least 139/120, the fourth team contributes at least 23/280. This gives 23p ≤ 280z, so p ≤ floor(280z/23) ≤ 13z. Thus ceil(p/13) ≤ z, and the z agents cycle through all residual slots. The conclusion concerns these fixed first three teams with an arbitrary fourth team.

**Definition 1.5 (Integer Residue Cycling).**

Lean statement: `D5/S3/Combinatorics/PinwheelCovering/Folding.roundRobin`

*Formalization.* `D5/S3/Combinatorics/PinwheelCovering/Folding.roundRobin` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The assigned index is the Euclidean remainder of the slot number modulo the positive team size.

**Theorem 1.6 (Repeated Residues and Team Size).**

Lean statement: `D5/S3/Combinatorics/PinwheelCovering/Folding.roundRobin_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PinwheelCovering/Folding.roundRobin_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two increasing integer slots with equal residue indices differ by a positive multiple of the team size.

**Theorem 1.7 (Filling a Calendar).**

Lean statement: `D5/S3/Combinatorics/PinwheelCovering/Folding.splice`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PinwheelCovering/Folding.splice` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A partial calendar with valid gaps combines with a residual schedule when the residual ranking is strictly increasing and takes each required residual gap back to a valid original gap.

## References

- Truth anchor: `D5/S3/Combinatorics/PinwheelCovering/Folding.IsSchedule`
- Truth anchor: `D5/S3/Combinatorics/PinwheelCovering/Folding.cover_kernel`
- Truth anchor: `D5/S3/Combinatorics/PinwheelCovering/Folding.cover_kernel_fourth`
- Truth anchor: `D5/S3/Combinatorics/PinwheelCovering/Folding.fold_team`
- Truth anchor: `D5/S3/Combinatorics/PinwheelCovering/Folding.roundRobin`
- Truth anchor: `D5/S3/Combinatorics/PinwheelCovering/Folding.roundRobin_gap`
- Truth anchor: `D5/S3/Combinatorics/PinwheelCovering/Folding.splice`
