# Two clocks with periods in the ratio two to three

## Abstract

Clocks on cycles in the ratio two to three whose cost difference triples one step before the common return.

One action moves from state to state, and every step has an integer charge. cost(x, k) is the total charge of the first k steps from x, and gap(k) = cost(x, k) - cost(y, k) for the two starts x and y.

**Theorem 1.1 (The gap can triple at the last step before the common return).**

$${(\forall d, r, \left(2 \le d \land 0 \le r\right) \Rightarrow {(\exists x, y, \left(\left(\left(\left(\left(\operatorname{positive}\left(charges\right) \land \operatorname{orbit}\left(x, 2 \cdot d\right) = x\right) \land \operatorname{orbit}\left(y, 3 \cdot d\right) = y\right) \land \operatorname{cost}\left(x, 2 \cdot d\right) = 2 \cdot d \cdot \left(4 \cdot r + 1\right)\right) \land \operatorname{cost}\left(y, 3 \cdot d\right) = 3 \cdot d \cdot \left(4 \cdot r + 1\right)\right) \land {(\forall k, k < 6 \cdot d - 1 \Rightarrow \left(-\left(2 \cdot r\right) \le \operatorname{gap}\left(k\right) \land \operatorname{gap}\left(k\right) \le 2 \cdot r\right))}\right) \land \operatorname{gap}\left(6 \cdot d - 1\right) = 6 \cdot r)})}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ArchiveClock/TwoThreePeriods.gap_triples_at_last_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The states, the action and the charges are part of what exists. Both clocks have the mean charge 4 r + 1. The starts return after 2 d and 3 d steps, so both are back after 6 d steps. A check of all steps before 6 d - 1 is therefore not enough for a bound at every step.

This is Omega.Computability.ArchivePeriod.archiveClock_two_three_finite_radius_factor_sharp.

## References

- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/TwoThreePeriods.gap_triples_at_last_step`
