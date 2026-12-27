# Archive clock estimates on archives of bounded length

## Abstract

The uniform error of clock estimates on archives of bounded length, and when the estimate of one archive exists.

A step function takes a state and an action. It is undefined when the action is illegal, and otherwise returns the next state and a reading. Each step has an integer cost. An archive is a finite list of actions, each with a reading. The replay of an archive w from a state x is defined when every action is legal and every reading agrees with the record, and replay(w, x) is then the accumulated integer cost. The comparison of readings is the Boolean function sameReading. The step function, the costs, this comparison and the finite list starts are arbitrary and are left out of the notation. The entry of starts at position i is start(i).

The statement decoder(h, r) says that some function d from archives to integers satisfies replay(w, start(i)) ≤ d(w) + r and d(w) ≤ replay(w, start(i)) + r for every archive w of length at most h and every listed start from which w replays. An equation with a replay includes that the replay is defined, and an expression start(i) includes that the position i is listed.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs. The module on weighted clock estimation through a fixed length states a criterion of the same form over Mathlib.

**Theorem 1.1 (The criterion for archives of bounded length).**

$${(\forall h, r, \operatorname{decoder}\left(h, r\right) \Leftrightarrow {(\forall i, j, w, a, b, \left(\left(\operatorname{length}\left(w\right) \le h \land \operatorname{replay}\left(w, \operatorname{start}\left(i\right)\right) = a\right) \land \operatorname{replay}\left(w, \operatorname{start}\left(j\right)\right) = b\right) \Rightarrow a - b \le 2 \cdot r)})}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ArchiveClock/FiniteHorizonEstimate.horizon_radius_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The positions i and j are arbitrary, so the condition bounds the difference in both directions. The theorem assumes nothing about the comparison of readings, and the states, actions and readings may form infinite types. An estimate for a replayed archive is the least cost plus r.

This is Omega.Computability.archive_decoder_through_iff.

**Theorem 1.2 (When one archive has an estimate).**

$${(\forall w, {(\exists a, \operatorname{approximate}\left(w\right) = a)} \Leftrightarrow {(\exists i, b, \operatorname{replay}\left(w, \operatorname{start}\left(i\right)\right) = b)})}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ArchiveClock/FiniteHorizonEstimate.estimate_returned_iff_replay_exists` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The computed value approximate(w) is undefined or a pair a of an integer estimate and a radius, as in the module on the uniform error of an archive clock. That module shows that a returned estimate is optimal. The theorem here says that an estimate is returned exactly for the archives that replay from some listed start.

This is Omega.Computability.approximateArchiveClock_some_iff.

## References

- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/FiniteHorizonEstimate.estimate_returned_iff_replay_exists`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/FiniteHorizonEstimate.horizon_radius_iff`
