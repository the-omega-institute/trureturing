# Cutoffs for a known number of starts

## Abstract

With k allowed starts among n states the shortest ambiguous archive of a clock has length at most 1 + n(n - 1)/2 - k(k - 1)/2, and this length is attained for all k from 2 to n.

A step takes a state and an action. It is undefined when the action is illegal, and otherwise returns the next state and a reading. Each step has an integer cost. An archive is a finite list of actions, each with a reading. It replays from a state when every action is legal and every reading agrees with the record. An archive is ambiguous when it replays from two allowed starts with different costs, and ambiguous(h) says that some archive of length at most h is ambiguous.

The statement exact says that one function of the archive returns the cost of every successful replay from an allowed start, and decoder(h) says this for archives of length at most h. The step, the costs, the comparison of readings and the list of allowed starts are left out of the notation.

The statement states(n) says that a list of length n contains every state, possibly with repetitions, and chosen(k) that k different states are allowed starts. pairs(n) is n(n - 1)/2, the number of pairs of different states.

The module on exact recovery has the bound n(n - 1)/2 for an unknown number of starts and five actions that attain it.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Exact recovery is decided by archives up to the cutoff).**

$${(\forall n, k, \left(\operatorname{states}\left(n\right) \land \operatorname{chosen}\left(k\right)\right) \Rightarrow \left(exact \Leftrightarrow \operatorname{decoder}\left(1 + \operatorname{pairs}\left(n\right) - \operatorname{pairs}\left(k\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ArchiveClock/StartCutoff.decoder_iff_through_start_cutoff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actions and readings may form infinite types, and nothing is assumed about the comparison of readings.

This is Omega.Computability.exact_archive_decoder_iff_through_start_cutoff.

**Theorem 1.2 (Exact recovery or an ambiguous archive within the cutoff).**

$${(\forall n, k, \left(\left(decidable \land \operatorname{states}\left(n\right)\right) \land \operatorname{chosen}\left(k\right)\right) \Rightarrow \left(exact \lor {(\exists w, \left(\left(\operatorname{differs}\left(w\right) \land 1 \le \operatorname{length}\left(w\right)\right) \land \operatorname{length}\left(w\right) \le 1 + \operatorname{pairs}\left(n\right) - \operatorname{pairs}\left(k\right)\right) \land \left(\neg \operatorname{ambiguous}\left(\operatorname{length}\left(w\right) - 1\right)\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ArchiveClock/StartCutoff.decoder_or_ambiguity_within_start_cutoff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The statement decidable says that a finite list contains every action and that Boolean functions decide equality of states and of readings. differs(w) says that w replays from two allowed starts with different costs. The theorem returns one of the two cases, because a search decides which one holds.

This is Omega.Computability.exact_archive_decoder_or_ambiguity_within_start_cutoff.

**Theorem 1.3 (The cutoff is attained).**

$${(\forall n, k, \left(2 \le k \land k \le n\right) \Rightarrow \left({(\forall j, 2 \cdot \operatorname{pairs}\left(j\right) = j \cdot \left(j - 1\right))} \land {(\exists c, \left(\left(\operatorname{exactStates}\left(c, n\right) \land \operatorname{exactStarts}\left(c, k\right)\right) \land \operatorname{ambiguous}\left(c, 1 + \operatorname{pairs}\left(n\right) - \operatorname{pairs}\left(k\right)\right)\right) \land \left(\neg \operatorname{ambiguous}\left(c, \operatorname{pairs}\left(n\right) - \operatorname{pairs}\left(k\right)\right)\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ArchiveClock/StartCutoff.start_cutoff_attained` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

c is a clock with one reading and the seven actions of one type, which does not depend on n and k. exactStates(c, n) says that a list of length n contains every state exactly once, and exactStarts(c, k) that the list of allowed starts has k members without repetition.

Hence this cutoff is the largest possible length of a shortest ambiguous archive for every n and every k from 2 to n.

These are Omega.Computability.archiveStatePairBudget_twice and seven_actions_attain_start_cutoff.

**Theorem 1.4 (The cutoff counts different starts).**

$$\operatorname{ambiguous}\left(triple, 3\right) \land \left(\neg \operatorname{ambiguous}\left(triple, 1 + \operatorname{pairs}\left(3\right) - \operatorname{pairs}\left(3\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ArchiveClock/StartCutoff.repeated_starts_do_not_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

triple is a clock with the three states 0, 1 and 2 whose starts are listed as 0, 0 and 1. Only two of the three listed starts are different.

This is Omega.Computability.repeated_start_exceeds_start_cutoff.

**Theorem 1.5 (Two actions that are legal everywhere attain the bound for all pairs).**

$${(\forall n, 2 \le n \Rightarrow {(\exists c, \left(\left(\operatorname{permutes}\left(c\right) \land \operatorname{exactStates}\left(c, n\right)\right) \land \operatorname{ambiguous}\left(c, \operatorname{pairs}\left(n\right)\right)\right) \land \left(\neg \operatorname{ambiguous}\left(c, \operatorname{pairs}\left(n\right) - 1\right)\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ArchiveClock/StartCutoff.two_total_actions_attain_pair_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

c is a clock with two actions, and permutes(c) says that each of them is legal in every state and permutes the states. The readings are natural numbers and may depend on the state.

This is Omega.Computability.two_total_actions_attain_pair_budget.

## References

- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/StartCutoff.decoder_iff_through_start_cutoff`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/StartCutoff.decoder_or_ambiguity_within_start_cutoff`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/StartCutoff.repeated_starts_do_not_count`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/StartCutoff.start_cutoff_attained`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/StartCutoff.two_total_actions_attain_pair_bound`
