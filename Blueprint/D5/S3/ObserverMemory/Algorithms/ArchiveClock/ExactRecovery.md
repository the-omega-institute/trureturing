# Exact recovery of an archive clock

## Abstract

When an archive determines the accumulated cost exactly, and the sharp length bound for a shortest ambiguous archive.

A step function takes a state and an action. It is undefined when the action is illegal, and otherwise returns the next state and a reading. Each step has an integer cost. An archive is a finite list of actions, each with a reading. The replay of an archive w from a state x is defined when every action is legal and every reading agrees with the record, and replay(w, x) is then the accumulated integer cost. The comparison of readings is the Boolean function sameReading. The step function, the costs, this comparison and the finite list starts are arbitrary and are left out of the notation. The entry of starts at position i is start(i).

The statement exact says that some function d from archives to integers satisfies d(w) = replay(w, start(i)) for every archive w and every listed start from which w replays. An equation with a replay includes that the replay is defined, and an expression start(i) includes that the position i is listed.

The statement ambiguous(l) says that some archive of length at most l replays from two listed starts with different costs.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs. The module on archive clock recovery states related criteria for finite systems over Mathlib, with the length bound n² for an ambiguous archive.

**Theorem 1.1 (Exact recovery and equal costs).**

$$exact \Leftrightarrow {(\forall i, j, w, a, b, \left(\operatorname{replay}\left(w, \operatorname{start}\left(i\right)\right) = a \land \operatorname{replay}\left(w, \operatorname{start}\left(j\right)\right) = b\right) \Rightarrow a = b)}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ArchiveClock/ExactRecovery.exact_recovery_iff_equal_costs` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The theorem assumes nothing about the comparison of readings, and the states, actions and readings may form infinite types. The decoder in the proof is computed from the finite list of starts, and it returns the least cost of a replay.

This is Omega.Computability.exact_archive_decoder_iff.

**Theorem 1.2 (Exact recovery and single steps).**

$${(\forall a, b, \operatorname{sameReading}\left(a, b\right) \Leftrightarrow a = b)} \Rightarrow \left(exact \Leftrightarrow {(\forall p, q, a, \left(\operatorname{reached}\left(p, q\right) \land \operatorname{sameStep}\left(p, q, a\right)\right) \Rightarrow \operatorname{cost}\left(p, a\right) = \operatorname{cost}\left(q, a\right))}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ArchiveClock/ExactRecovery.exact_recovery_iff_reachable_steps` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The statement reached(p, q) says that one archive, possibly empty, leads from two listed starts to the states p and q. The statement sameStep(p, q, a) says that the action a is legal at both states and returns equal readings there. The hypothesis says that the comparison of readings decides equality.

The criterion inspects single steps, so it can be checked by a search through the reached pairs of states.

This is Omega.Computability.exact_archive_decoder_iff_reachable_edges.

**Theorem 1.3 (Exact recovery or a short ambiguous archive).**

$$\left({(\forall a, b, \operatorname{sameReading}\left(a, b\right) \Leftrightarrow a = b)} \land \operatorname{finite}\left(n\right)\right) \Rightarrow \left(\left(exact \lor {(\exists w, \left(\left(\operatorname{differs}\left(w\right) \land 1 \le \operatorname{length}\left(w\right)\right) \land 2 \cdot \operatorname{length}\left(w\right) \le n \cdot \left(n - 1\right)\right) \land \left(\neg {(\operatorname{ambiguous}\left(\operatorname{length}\left(w\right) - 1\right))}\right))}\right) \land \left(exact \Rightarrow {(\forall w, \neg {(\operatorname{differs}\left(w\right))})}\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ArchiveClock/ExactRecovery.exact_recovery_or_shortest_ambiguity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The statement finite(n) says that a finite list contains every action, that a list of length n contains every state, and that a Boolean function decides equality of states. The statement differs(w) says that w replays from two listed starts with different costs.

The first part returns one of the two alternatives without the law of excluded middle, because a search decides which one holds. In the second case the archive is shortest: no archive with fewer actions replays from two listed starts with different costs. Its length is at most n(n - 1)/2. The second part says that the two alternatives exclude each other. The list of states may contain repetitions.

This combines Omega.Computability.exact_archive_decoder_or_short_ambiguity and Omega.Computability.exact_archive_decoder_excludes_ambiguity.

**Theorem 1.4 (The length bound is attained with five actions).**

$${(\forall n, 2 \le n \Rightarrow {(\exists l, 2 \cdot l = n \cdot \left(n - 1\right) \land \operatorname{clock}\left(n, l\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ArchiveClock/ExactRecovery.five_actions_attain_length_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The statement clock(n, l) says that some clock with five actions, one reading and exactly n states, together with a list of starts, satisfies ambiguous(l) and does not satisfy ambiguous(l - 1). The five actions are the constructors of one type, which does not depend on n. The exact number of states is expressed by a list of length n that contains every state at exactly one position.

Hence n(n - 1)/2 is the largest possible length of a shortest ambiguous archive for every n ≥ 2, already among clocks with five actions.

This is Omega.Computability.five_actions_attain_pair_budget with Omega.Computability.archiveStatePairBudget_twice.

## References

- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/ExactRecovery.exact_recovery_iff_equal_costs`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/ExactRecovery.exact_recovery_iff_reachable_steps`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/ExactRecovery.exact_recovery_or_shortest_ambiguity`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/ExactRecovery.five_actions_attain_length_bound`
