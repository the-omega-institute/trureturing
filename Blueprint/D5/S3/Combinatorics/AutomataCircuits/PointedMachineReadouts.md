# Machines with explicit states and their readouts

## Abstract

Every sequence is the readout of a machine with explicit states, and two machines have equal readouts exactly when some relation between their states contains the two start states, holds only between states with equal items, and is kept by both steps.

A machine M has a start state start(M) and a step. In the state s it emits the item out(M, s) and either stops or moves to the state next(M, s). The item with number k is read(M, k), and read(M, k) = none if the machine has stopped before. reads(M, f) says that read(M, k) = f(k) for every k, and never(M) that the machine never stops.

Sequences are compared at every index. from(M, s) is the machine with the same steps and the start s, and skip(m, M) the machine started in the state reached after m steps.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Every sequence is the readout of a machine).**

$${(\forall f, \operatorname{reads}\left(\operatorname{machine}\left(f\right), f\right))} \land {(\forall M, \left(\operatorname{never}\left(M\right) \Leftrightarrow {(\exists f, \operatorname{reads}\left(M, f\right))}\right) \land {(\forall f, g, \left(\operatorname{reads}\left(M, f\right) \land \operatorname{reads}\left(M, g\right)\right) \Rightarrow {(\forall k, \operatorname{f}\left(k\right) = \operatorname{g}\left(k\right))})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AutomataCircuits/PointedMachineReadouts.sequences_are_readouts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

machine(f) has the natural numbers as states and emits f(k) in the state k. The theorem does not say that f is computable.

These are Omega.Machine.reads_ofStream, productive_iff_reads and reads_unique.

**Theorem 1.2 (Which sequences with missing items are readouts).**

$${(\forall r, {(\exists M, {(\forall k, \operatorname{read}\left(M, k\right) = \operatorname{r}\left(k\right))})} \Leftrightarrow \left(\operatorname{r}\left(0\right) \ne none \land {(\forall k, \operatorname{r}\left(k\right) = none \Rightarrow \operatorname{r}\left(k + 1\right) = none)}\right))} \land {(\forall M, {(\exists N, {(\forall k, \operatorname{read}\left(N, k\right) = \operatorname{read}\left(M, k\right))})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AutomataCircuits/PointedMachineReadouts.readout_iff_no_item_after_missing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The machines M in the first clause and N in the last one have the natural numbers as states.

These are Omega.Machine.exists_readout_iff and exists_natural_machine.

**Theorem 1.3 (Agreement of two machines).**

$${(\forall E, M, N, \operatorname{agree}\left(E, M, N\right) \Leftrightarrow {(\exists R, \operatorname{simulation}\left(E, M, N, R\right))})} \land {(\forall M, N, \operatorname{agree}\left(equality, M, N\right) \Leftrightarrow {(\forall k, \operatorname{read}\left(M, k\right) = \operatorname{read}\left(N, k\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AutomataCircuits/PointedMachineReadouts.agreement_iff_simulation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

agree(E, M, N) says that at every index both machines have stopped, or both have items related by E. simulation(E, M, N, R) says that R relates the starts, that related states emit items related by E, and that both stop or move to related states.

These are Omega.Machine.agree_iff_simulation and agree_eq_iff.

**Theorem 1.4 (The readout is the only unfolding).**

$${(\forall M, {(\forall p, \operatorname{unfolds}\left(M, p\right) \Leftrightarrow {(\forall s, k, \operatorname{p}\left(s, k\right) = \operatorname{read}\left(\operatorname{from}\left(M, s\right), k\right))})} \land {(\forall p, q, \left(\operatorname{unfoldsForever}\left(M, p\right) \land \operatorname{unfoldsForever}\left(M, q\right)\right) \Rightarrow {(\forall s, \operatorname{never}\left(\operatorname{from}\left(M, s\right)\right) \Rightarrow {(\forall k, \operatorname{p}\left(s, k\right) = \operatorname{q}\left(s, k\right))})})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AutomataCircuits/PointedMachineReadouts.readout_is_only_unfolding` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

unfolds(M, p) says that p(s, 0) is the item of s and that p(s, k + 1) is p(t, k) for the next state t, or none if there is no next state. unfoldsForever is the version for items without none. The theorem gives equal values at every index and does not claim an equality of functions.

These are Omega.Machine.unfolds_iff and unfoldsForever_unique.

**Theorem 1.5 (The pair of two machines).**

$${(\forall c, M, N, {(\forall k, \operatorname{read}\left(\operatorname{pair}\left(c, M, N\right), k\right) = \operatorname{both}\left(c, \operatorname{read}\left(M, k\right), \operatorname{read}\left(N, k\right)\right))} \land \left(\operatorname{never}\left(\operatorname{pair}\left(c, M, N\right)\right) \Leftrightarrow \left(\operatorname{never}\left(M\right) \land \operatorname{never}\left(N\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AutomataCircuits/PointedMachineReadouts.pair_machine_readout` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

both(c, x, y) is c applied to two items, and none if one of them is missing.

These are Omega.Machine.readout_pair and productive_pair_iff.

**Theorem 1.6 (Later starts and chosen indices).**

$${(\forall M, {(\forall m, \operatorname{read}\left(M, m\right) \ne none \Rightarrow {(\forall k, \operatorname{read}\left(\operatorname{skip}\left(m, M\right), k\right) = \operatorname{read}\left(M, k + m\right))})} \land {(\forall f, \left(\operatorname{monotone}\left(f\right) \land \operatorname{read}\left(M, \operatorname{f}\left(0\right)\right) \ne none\right) \Rightarrow {(\forall k, \operatorname{read}\left(\operatorname{resample}\left(f, M\right), k\right) = \operatorname{read}\left(M, \operatorname{f}\left(k\right)\right))})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AutomataCircuits/PointedMachineReadouts.later_start_and_chosen_indices` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

resample(f, M) starts at the index f(0) and makes f(k + 1) - f(k) steps for each of its own.

These are Omega.Machine.readout_skip and readout_resample.

**Theorem 1.7 (Repeated division as a machine).**

$${(\forall B, \left(2 \le B \Rightarrow {(\forall N, k, \left(k < \operatorname{max}\left(1, \operatorname{digits}\left(B, N\right)\right) \Rightarrow \operatorname{read}\left(\operatorname{division}\left(B, N\right), k\right) = \operatorname{digit}\left(B, N, k\right)\right) \land \left(\operatorname{max}\left(1, \operatorname{digits}\left(B, N\right)\right) \le k \Rightarrow \operatorname{read}\left(\operatorname{division}\left(B, N\right), k\right) = none\right))}\right) \land \left({(\forall N, {(\exists k, \operatorname{read}\left(\operatorname{division}\left(B, N\right), k\right) = none)})} \Leftrightarrow B \ne 1\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AutomataCircuits/PointedMachineReadouts.repeated_division_readout` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

division(B, N) emits the remainder of the state modulo B and hands over the quotient until this is zero. digits(B, N) is the number of digits of N in base B and digit(B, N, k) the digit with index k. For N = 0 one item zero is emitted.

These are Omega.Machine.readout_division and division_stops_iff.

## References

- Truth anchor: `D5/S3/Combinatorics/AutomataCircuits/PointedMachineReadouts.agreement_iff_simulation`
- Truth anchor: `D5/S3/Combinatorics/AutomataCircuits/PointedMachineReadouts.later_start_and_chosen_indices`
- Truth anchor: `D5/S3/Combinatorics/AutomataCircuits/PointedMachineReadouts.pair_machine_readout`
- Truth anchor: `D5/S3/Combinatorics/AutomataCircuits/PointedMachineReadouts.readout_iff_no_item_after_missing`
- Truth anchor: `D5/S3/Combinatorics/AutomataCircuits/PointedMachineReadouts.readout_is_only_unfolding`
- Truth anchor: `D5/S3/Combinatorics/AutomataCircuits/PointedMachineReadouts.repeated_division_readout`
- Truth anchor: `D5/S3/Combinatorics/AutomataCircuits/PointedMachineReadouts.sequences_are_readouts`
