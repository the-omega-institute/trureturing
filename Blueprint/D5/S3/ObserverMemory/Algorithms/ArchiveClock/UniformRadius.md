# Uniform error of an archive clock

## Abstract

The least error of a clock estimate for one archive, and finite criteria for a uniform error over all archives.

A step function takes a state and an action. It is undefined when the action is illegal, and otherwise returns the next state and a reading. Each step has an integer cost. An archive is a finite list of actions, each with a reading. The replay of an archive w from a state x is defined when every action is legal and every reading agrees with the record, and replay(w, x) is then the accumulated integer cost. The step function, the costs, the comparison sameReading and the finite list starts are arbitrary and are left out of the notation. The entry of starts at position i is start(i), and the entry of states at position i is state(i).

The statement fits(w, e, r) says that for every listed start x at which replay(w, x) is defined, replay(w, x) ≤ e + r and e ≤ replay(w, x) + r. The statement decoder(r) says that some function d from archives to integers satisfies fits(w, d(w), r) for every archive w.

For listed starts x and y, a common archive is one whose replays from x and from y are both defined. Such an archive leads from the pair (x, y) to a pair of states. The statement certificate(h, D) says two things for all listed starts x and y. A common archive that leads from a pair reachable from (x, y) back to that pair has equal costs on both sides. For every common archive w of length at most h, replay(w, x) - replay(w, y) ≤ D and replay(w, y) - replay(w, x) ≤ D.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs. The module on weighted archive clocks states a criterion of the same form for systems with decidable domains, and its proof uses classical logic.

**Theorem 1.1 (The best estimate for one archive).**

$${(\forall w, e, r, \operatorname{approximate}\left(w\right) = \operatorname{some}\left(e, r\right) \Rightarrow \left(\operatorname{fits}\left(w, e, r\right) \land {(\forall f, s, \operatorname{fits}\left(w, f, s\right) \Rightarrow r \le s)}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ArchiveClock/UniformRadius.archive_estimate_optimal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The computed value approximate(w) is undefined or a pair of an integer estimate e and a natural number r. It is formed from the least and the greatest cost of a replay from a listed start. The radius is half of their difference, rounded up, and the estimate is the least cost plus the radius. The theorem assumes nothing about the comparison of readings.

This is Omega.Computability.approximateArchiveClock_optimal.

**Theorem 1.2 (No estimate means no replay).**

$${(\forall w, \operatorname{approximate}\left(w\right) = undefined \Rightarrow {(\forall i, c, \neg {(\operatorname{replay}\left(w, \operatorname{start}\left(i\right)\right) = c)})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ArchiveClock/UniformRadius.no_estimate_excludes_replays` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The equation in the conclusion includes that start(i) is listed and that the replay is defined. The theorem assumes nothing about the comparison of readings.

The two theorems together say that approximate(w) is defined whenever some replay of w from a listed start is defined, and that it is then a best estimate. For an archive without such a replay they do not exclude that a value is returned. The definition returns undefined in that case, because it takes the least and the greatest cost of an empty set of replays.

This is Omega.Computability.approximateArchiveClock_none.

**Theorem 1.3 (The finite criterion with a list of pairs).**

$${(\forall r, \left(\left({(\forall a, b, \operatorname{sameReading}\left(a, b\right) \Leftrightarrow a = b)} \land {(\forall x, y, x = y \lor \left(\neg {(x = y)}\right))}\right) \land {(\forall p, q, \left(\operatorname{reached}\left(p, q\right) \land \left(\neg {(p = q)}\right)\right) \Rightarrow {(\exists i, \operatorname{pair}\left(i\right) = {(p, q)})})}\right) \Rightarrow \left(\operatorname{decoder}\left(r\right) \Leftrightarrow \operatorname{certificate}\left(\operatorname{length}\left(pairs\right), \operatorname{plus}\left(r, r\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ArchiveClock/UniformRadius.uniform_radius_iff_pair_cover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The statement reached(p, q) says that some common archive, possibly empty, leads from a pair of listed starts to the pair (p, q). The list pairs contains ordered pairs of states, and pair(i) is its entry at position i. The third hypothesis says that every reached pair of different states occurs in the list. The list may contain further pairs and repetitions. The first two hypotheses say that the comparison of readings decides equality and that two states are equal or different.

The length bound is the length of the list. A list of the reached pairs of different states alone can be much shorter than a list of all pairs of different states.

This is Omega.Computability.archive_uniform_radius_iff_pair_cover.

**Theorem 1.4 (The finite criterion for a uniform error).**

$${(\forall r, \left(\left({(\forall a, b, \operatorname{sameReading}\left(a, b\right) \Leftrightarrow a = b)} \land {(\forall x, y, x = y \lor \left(\neg {(x = y)}\right))}\right) \land {(\forall x, {(\exists i, \operatorname{state}\left(i\right) = x)})}\right) \Rightarrow \left(\operatorname{decoder}\left(r\right) \Leftrightarrow \operatorname{certificate}\left(\operatorname{length}\left(states\right) \cdot \operatorname{pred}\left(\operatorname{length}\left(states\right)\right), \operatorname{plus}\left(r, r\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ArchiveClock/UniformRadius.uniform_radius_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This follows from the previous criterion. Let pairs list the pairs of entries at different positions of the list states. It has n(n - 1) entries, and it contains every pair of different states because states is complete. The hypotheses say that the comparison of readings decides equality, that two states are equal or different, and that the list states contains every state. The length bound is n(n - 1) for a list of n states, since pred(n) = n - 1 for positive n and pred(0) = 0. The list may repeat states. The law of excluded middle gives the second hypothesis for every type of states.

This is Omega.Computability.archive_uniform_radius_iff.

**Theorem 1.5 (The least uniform error).**

$${(\forall D, r, i, j, w, \left(\left(\left(\left(\left({(\forall a, b, \operatorname{sameReading}\left(a, b\right) \Leftrightarrow a = b)} \land {(\forall x, y, x = y \lor \left(\neg {(x = y)}\right))}\right) \land {(\forall x, {(\exists i, \operatorname{state}\left(i\right) = x)})}\right) \land \operatorname{certificate}\left(\operatorname{length}\left(states\right) \cdot \operatorname{pred}\left(\operatorname{length}\left(states\right)\right), D\right)\right) \land \operatorname{length}\left(w\right) \le \operatorname{length}\left(states\right) \cdot \operatorname{pred}\left(\operatorname{length}\left(states\right)\right)\right) \land \operatorname{minus}\left(\operatorname{replay}\left(w, \operatorname{start}\left(i\right)\right), \operatorname{replay}\left(w, \operatorname{start}\left(j\right)\right)\right) = D\right) \Rightarrow \left(\operatorname{decoder}\left(r\right) \Leftrightarrow \operatorname{half}\left(D\right) \le r\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ArchiveClock/UniformRadius.least_uniform_radius_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The number half(D) is D/2 rounded up. The premise with the replays includes that both starts are listed and that both replays are defined. Thus D bounds the cost differences on all common archives of length at most n(n - 1), and one of these archives attains it.

This is Omega.Computability.archive_least_uniform_radius_iff.

## References

- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/UniformRadius.archive_estimate_optimal`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/UniformRadius.least_uniform_radius_iff`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/UniformRadius.no_estimate_excludes_replays`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/UniformRadius.uniform_radius_iff`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/UniformRadius.uniform_radius_iff_pair_cover`
