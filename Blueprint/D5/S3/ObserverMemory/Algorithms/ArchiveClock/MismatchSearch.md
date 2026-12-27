# Search for an archive with two costs

## Abstract

An archive returned by breadth-first search has two costs. With all actions listed it is shortest and an empty queue certifies agreement. For n states n(n-1)/2 scans suffice.

States, actions, readings, costs, archives and replays are those of the module on the uniform error of an archive clock. The step function, the costs, the finite lists starts and actions, and the comparisons sameState, sameReading and sameCost are arbitrary and are left out of the notation. The entries at position i of the lists starts, actions and states are start(i), action(i) and state(i).

The search keeps a queue of pairs of states and a list of visited pairs. At the start it queues each pair of different listed starts once, up to order. Each scan removes one pair and tries the listed actions in order. For an action legal at both states with equal readings, unequal costs end the search with the archive that led to the pair, extended by this action. Equal costs queue the pair of next states if its states differ and it has not been visited, up to order.

With at most k scans, search(k) has one of three values. The value mismatch(m) carries two positions left(m) and right(m) in the list of starts and an archive archive(m). The value exhausted says that the queue became empty. The value fuelExhausted says that a pair was left in the queue after k scans.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (A returned mismatch is genuine).**

$${(\forall k, m, \left(\left({(\forall a, b, \operatorname{sameReading}\left(a, b\right) \Leftrightarrow a = b)} \land {(\forall a, b, \operatorname{sameCost}\left(a, b\right) \Leftrightarrow a = b)}\right) \land \operatorname{search}\left(k\right) = \operatorname{mismatch}\left(m\right)\right) \Rightarrow \left(\left(\operatorname{differs}\left(\operatorname{archive}\left(m\right), \operatorname{left}\left(m\right), \operatorname{right}\left(m\right)\right) \land 1 \le \operatorname{length}\left(\operatorname{archive}\left(m\right)\right)\right) \land \operatorname{length}\left(\operatorname{archive}\left(m\right)\right) \le k\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ArchiveClock/MismatchSearch.returned_mismatch_replays` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The statement differs(w, i, j) says that both starts are listed, that replay(w, start(i)) and replay(w, start(j)) are defined, and that they are different. The hypotheses say that the comparisons of readings and of costs decide equality. The list actions may omit actions, and the theorem assumes nothing about the comparison of states. With an incomplete list the archive found is genuine, but a shorter one may exist.

The first conjunct is Omega.Computability.searchArchiveClock_sound, and the two bounds are Omega.Computability.searchArchiveClock_length_bounds.

**Theorem 1.2 (A returned mismatch is shortest).**

$${(\forall k, m, \left(\left(\left(\left({(\forall x, y, \operatorname{sameState}\left(x, y\right) \Leftrightarrow x = y)} \land {(\forall a, b, \operatorname{sameReading}\left(a, b\right) \Leftrightarrow a = b)}\right) \land {(\forall a, b, \operatorname{sameCost}\left(a, b\right) \Leftrightarrow a = b)}\right) \land {(\forall a, {(\exists j, \operatorname{action}\left(j\right) = a)})}\right) \land \operatorname{search}\left(k\right) = \operatorname{mismatch}\left(m\right)\right) \Rightarrow \left(\neg {({(\exists w, i, j, \operatorname{length}\left(w\right) \le \operatorname{pred}\left(\operatorname{length}\left(\operatorname{archive}\left(m\right)\right)\right) \land \operatorname{differs}\left(w, i, j\right))})}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ArchiveClock/MismatchSearch.returned_mismatch_shortest` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The hypotheses say that the three comparisons decide equality and that the list actions contains every action. By the previous theorem the archive found has at least one action and itself replays with two different costs, so it is a shortest archive with this property.

This is Omega.Computability.searchArchiveClock_shortest.

**Theorem 1.3 (An empty queue certifies agreement).**

$${(\forall k, \left(\left(\left(\left({(\forall x, y, \operatorname{sameState}\left(x, y\right) \Leftrightarrow x = y)} \land {(\forall a, b, \operatorname{sameReading}\left(a, b\right) \Leftrightarrow a = b)}\right) \land {(\forall a, b, \operatorname{sameCost}\left(a, b\right) \Leftrightarrow a = b)}\right) \land {(\forall a, {(\exists j, \operatorname{action}\left(j\right) = a)})}\right) \land \operatorname{search}\left(k\right) = exhausted\right) \Rightarrow {(\forall w, i, j, \left(\operatorname{defined}\left(w, i\right) \land \operatorname{defined}\left(w, j\right)\right) \Rightarrow \operatorname{replay}\left(w, \operatorname{start}\left(i\right)\right) = \operatorname{replay}\left(w, \operatorname{start}\left(j\right)\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ArchiveClock/MismatchSearch.exhausted_replays_agree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The statement defined(w, i) says that start(i) is listed and that replay(w, start(i)) is defined. The archive w has arbitrary length.

This is Omega.Computability.searchArchiveClock_exhausted_replay_agreement.

**Theorem 1.4 (A sufficient number of scans).**

$${(\forall k, \left(\left({(\forall x, y, \operatorname{sameState}\left(x, y\right) \Leftrightarrow x = y)} \land {(\forall x, {(\exists i, \operatorname{state}\left(i\right) = x)})}\right) \land \operatorname{pairs}\left(\operatorname{length}\left(states\right)\right) \le k\right) \Rightarrow \left(\neg {(\operatorname{search}\left(k\right) = fuelExhausted)}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ArchiveClock/MismatchSearch.pair_budget_suffices` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here pairs(0) = 0 and pairs(n + 1) = n + pairs(n), so pairs(n) = n(n - 1)/2 is the number of unordered pairs of different positions in a list of length n. The list states contains every state. The theorem assumes nothing about the comparisons of readings and costs or about the list of actions.

This is Omega.Computability.searchArchiveClock_decidesWithinPairBudget.

## References

- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/MismatchSearch.exhausted_replays_agree`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/MismatchSearch.pair_budget_suffices`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/MismatchSearch.returned_mismatch_replays`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/MismatchSearch.returned_mismatch_shortest`
