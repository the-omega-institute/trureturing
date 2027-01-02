# Archive clocks with one action

## Abstract

With one action, readings compared by equality and k allowed starts among n states, some archive of length at most n - k + 1 is ambiguous if any archive is, and this length is attained for all k from 2 to n.

A step takes a state and an action. It is undefined when the action is illegal, and otherwise returns the next state and a reading. Each step has an integer cost. An archive is a finite list of actions, each with a reading. It replays from a state when every action is legal and every reading agrees with the record. An archive is ambiguous when it replays from two allowed starts with different costs, and ambiguous(h) says that some archive of length at most h is ambiguous.

The statement exact says that one function of the archive returns the cost of every successful replay from an allowed start, and decoder(h) says this for archives of length at most h. The step, the costs, the comparison of readings and the list of allowed starts are left out of the notation.

The statement states(n) says that a list of length n contains every state, possibly with repetitions, and chosen(k) that k different states are allowed starts. With one action an archive of length h is the list of the h readings along one orbit.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Two given states disagree early).**

$${(\forall n, x, y, h, \left(\left(oneAction \land \operatorname{states}\left(n\right)\right) \land \operatorname{ambiguousPair}\left(x, y, h\right)\right) \Rightarrow \operatorname{ambiguousPair}\left(x, y, n - 1\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ArchiveClock/OneActionClocks.given_starts_disagree_early` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The statement oneAction says that any two actions are equal; the action may be illegal in some states. ambiguousPair(x, y, h) says that some archive of length at most h replays from x and from y with different costs. Nothing is assumed about the comparison of readings.

This is Omega.Computability.one_action_ambiguity_within.

**Theorem 1.2 (Exact recovery with one action is decided by short archives).**

$${(\forall n, k, \left(\left(\left(oneAction \land equalReadings\right) \land \operatorname{states}\left(n\right)\right) \land \operatorname{chosen}\left(k\right)\right) \Rightarrow \left(\left(exact \Leftrightarrow \operatorname{decoder}\left(1 + n - k\right)\right) \land {(\forall h, \operatorname{ambiguous}\left(h\right) \Rightarrow \operatorname{ambiguous}\left(1 + n - k\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ArchiveClock/OneActionClocks.decoder_iff_through_start_cutoff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The statement equalReadings says that the comparison of readings decides equality.

These are Omega.Computability.one_action_exact_decoder_iff_through_start_cutoff and one_action_allowed_ambiguity_within_start_cutoff.

**Theorem 1.3 (The length n - k + 1 is attained).**

$${(\forall n, k, \left(2 \le k \land k \le n\right) \Rightarrow {(\exists c, \left(\left(\operatorname{exactStates}\left(c, n\right) \land \operatorname{exactStarts}\left(c, k\right)\right) \land \operatorname{ambiguous}\left(c, 1 + n - k\right)\right) \land \left(\neg \operatorname{ambiguous}\left(c, n - k\right)\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ArchiveClock/OneActionClocks.start_cutoff_attained` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

c is a clock with one action, which is legal in every state, and a constant reading. exactStates(c, n) says that a list of length n contains every state exactly once, and exactStarts(c, k) that the list of allowed starts has k members without repetition. For k = 2 the length is n - 1, the bound for two given states.

This is Omega.Computability.one_action_attains_start_cutoff.

**Theorem 1.4 (The comparison of readings must decide equality).**

$$\left(\left(\operatorname{states}\left(blur, 4\right) \land \operatorname{chosen}\left(blur, 3\right)\right) \land \operatorname{ambiguous}\left(blur, 3\right)\right) \land \left(\neg \operatorname{ambiguous}\left(blur, 1 + 4 - 3\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ArchiveClock/OneActionClocks.equal_readings_needed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

blur is a clock with one action, legal everywhere, four states and three different allowed starts, in which a missing reading agrees with every recorded one.

This is Omega.Computability.one_action_start_cutoff_needs_equal_readings.

## References

- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/OneActionClocks.decoder_iff_through_start_cutoff`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/OneActionClocks.equal_readings_needed`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/OneActionClocks.given_starts_disagree_early`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/OneActionClocks.start_cutoff_attained`
