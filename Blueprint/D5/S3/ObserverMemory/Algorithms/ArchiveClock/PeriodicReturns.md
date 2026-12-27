# Uniform clock estimates for periodic state sequences

## Abstract

Finite criteria for a uniform clock estimate when the state sequences from the starts become periodic.

The next state depends only on the state. The reading and the integer cost of a step may depend on the state and on the action, and every action is legal. An archive lists the actions with their readings. An integer estimate from the archive has the uniform radius r when, for every archive, it is within r of the cost of every replay of the archive from a listed start.

A word of actions matches for two starts x and y when it gives the same readings from both, and gap(w) is its cost from x minus its cost from y. The orbit of a start is its sequence of states.

**Theorem 1.1 (A uniform radius for two starts whose state sequences return).**

$${(\forall x, y, m, r, \left(\left(0 < m \land \operatorname{orbit}\left(x, m\right) = x\right) \land \operatorname{orbit}\left(y, m\right) = y\right) \Rightarrow \left(\operatorname{estimate}\left(x, y, r\right) \Leftrightarrow \left({(\forall w, \left(\operatorname{length}\left(w\right) = m \land \operatorname{matches}\left(w\right)\right) \Rightarrow \operatorname{gap}\left(w\right) = 0)} \land {(\forall w, \left(\operatorname{length}\left(w\right) < m \land \operatorname{matches}\left(w\right)\right) \Rightarrow \left(-\left(2 \cdot r\right) \le \operatorname{gap}\left(w\right) \land \operatorname{gap}\left(w\right) \le 2 \cdot r\right))}\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ArchiveClock/PeriodicReturns.radius_iff_matching_word_costs` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

estimate(x, y, r) says that an estimate with the uniform radius r exists for the starts x and y. m is a common return time and need not be the least one. Words longer than m need no check.

This is Omega.Computability.ArchivePeriod.decoder_iff_period_word_bounds.

**Theorem 1.2 (The criterion through computed extremes).**

$$\operatorname{certified}\left(choose\right) \Rightarrow \left({(\forall k, x, y, \operatorname{extremes}\left(k, x, y, \operatorname{computed}\left(k, x, y\right)\right))} \land {(\forall x, y, m, r, \left(\left(0 < m \land \operatorname{orbit}\left(x, m\right) = x\right) \land \operatorname{orbit}\left(y, m\right) = y\right) \Rightarrow \left(\operatorname{estimate}\left(x, y, r\right) \Leftrightarrow \left(\operatorname{within}\left(0, \operatorname{computed}\left(m, x, y\right)\right) \land {(\forall k, k < m \Rightarrow \operatorname{within}\left(2 \cdot r, \operatorname{computed}\left(k, x, y\right)\right))}\right)\right))}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ArchiveClock/PeriodicReturns.radius_iff_computed_extremes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every pair of states, choose returns two actions with equal readings and with the least and the greatest cost difference, or reports that no action has equal readings. From these choices, computed(k, x, y) returns the least and the greatest gap of the matching words of length k, or reports that there is none. within(s, u) says that both values in u lie between -s and s; it holds when there is no matching word.

This is Omega.Computability.ArchivePeriod.matchingExtrema_correct and Omega.Computability.ArchivePeriod.decoder_iff_period_extrema.

**Theorem 1.3 (One action and any finite list of starts).**

$${(\forall r, \operatorname{estimate}\left(starts, r\right) \Leftrightarrow {(\forall x, y, \operatorname{gap}\left(x, y, \operatorname{joint}\left(x, y\right) + \operatorname{common}\left(x, y\right)\right) = \operatorname{gap}\left(x, y, \operatorname{joint}\left(x, y\right)\right) \land {(\forall k, k < \operatorname{joint}\left(x, y\right) + \operatorname{common}\left(x, y\right) \Rightarrow \left(-\left(2 \cdot r\right) \le \operatorname{gap}\left(x, y, k\right) \land \operatorname{gap}\left(x, y, k\right) \le 2 \cdot r\right))})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ArchiveClock/PeriodicReturns.radius_iff_joint_period_gaps` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

There is one action and one reading, and x and y run over the list of starts. For every start x the state sequence repeats after tail(x) steps with the positive period period(x). joint(x, y) is the larger tail, common(x, y) is the least common multiple of the periods, and gap(x, y, k) is the difference of the costs of the first k steps.

This is Omega.Computability.ArchivePeriod.oneActionUniformRadius_iff_joint_window.

## References

- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/PeriodicReturns.radius_iff_computed_extremes`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/PeriodicReturns.radius_iff_joint_period_gaps`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/PeriodicReturns.radius_iff_matching_word_costs`
