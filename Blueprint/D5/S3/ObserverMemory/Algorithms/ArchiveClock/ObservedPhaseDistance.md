# Two periodic sequences observed over a finite window

## Abstract

The largest difference of two periodic integer sequences at a tick, from bounds observed in the first p + q - gcd p q ticks.

p and q are positive natural numbers. The phases of a sequence of period p are the remainders modulo p, and likewise for q; the phases of the two sequences are different vertices of a graph. An edge joins the two phases of each tick k < p + q - gcd(p, q). left(k) and right(k) are the phases of the two sequences at the tick k.

**Theorem 1.1 (The greatest difference is the distance of the phases times the tolerance).**

$${(\forall p, q, k, r, \left(0 < p \land 0 < q\right) \Rightarrow {(\exists n, \left(\operatorname{distance}\left(\operatorname{left}\left(k\right), \operatorname{right}\left(k\right)\right) = n \land {(\forall f, g, \operatorname{admissible}\left(f, g, r\right) \Rightarrow \operatorname{abs}\left(\operatorname{f}\left(k\right) - \operatorname{g}\left(k\right)\right) \le n \cdot r)}\right) \land {(\exists f, g, \operatorname{admissible}\left(f, g, r\right) \land \operatorname{abs}\left(\operatorname{f}\left(k\right) - \operatorname{g}\left(k\right)\right) = n \cdot r)})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ArchiveClock/ObservedPhaseDistance.greatest_difference_at_tick` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

distance(left(k), right(k)) = n says that a shortest walk between the two phases has n edges; such a walk exists at every tick. admissible(f, g, r) says that f and g are integer sequences with the periods p and q, not necessarily the least ones, that differ by at most r at every tick of the window.

This is Omega.Computability.ArchivePeriod.observedPhase_exact_periodic_gap.

## References

- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/ObservedPhaseDistance.greatest_difference_at_tick`
