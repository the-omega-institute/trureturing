# Clocks with a prescribed mean and observed tolerances

## Abstract

The greatest directed cost difference of two periodic clocks with a common mean and observed tolerances, as a least walk weight, with bounds from the mean.

Two clocks run on one action, and every step has a positive integer charge. The starts return after p and after q steps, and both clocks have the mean charge t / d, where d divides p and q. At every step i < p + q - gcd(p, q) the accumulated charges of the two clocks differ by at most tol(i). For given d and tol, greatest(p, q, t, k, g) says that g is the greatest value, over all such pairs of clocks with states in the lowest universe, of the charge of the clock of period p after k steps minus the charge of the clock of period q.

left(k) and right(k) are the phases of the two clocks at the step k, the remainders of k modulo p and modulo q. In the graph G(t) the two phases of an observed step i are joined in both directions with the weight tol(i), and the two initial phases are joined with the weight 0. The phase at the step i + 1 also has an edge to the phase of the same clock at the step i, with the weight floor((i + 1) t / d) - floor(i t / d) - 1. In the graph O only the observed pairs are joined, and the two initial phases are one vertex.

**Theorem 1.1 (The greatest gap is the least weight of a walk).**

$${(\forall p, q, d, t, tol, k, \left(\left(\left(\left(\left(0 < p \land 0 < q\right) \land 0 < d\right) \land d \le t\right) \land \operatorname{divides}\left(d, p\right)\right) \land \operatorname{divides}\left(d, q\right)\right) \Rightarrow {(\exists g, \operatorname{greatest}\left(p, q, t, k, g\right) \land \operatorname{leastWeight}\left(\operatorname{G}\left(t\right), \operatorname{right}\left(k\right), \operatorname{left}\left(k\right)\right) = g)})}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ArchiveClock/PrescribedMeanGap.greatest_gap_is_least_walk_weight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The walks lead from the phase of the second clock to the phase of the first. The condition d <= t is needed because every charge is at least 1.

This is Omega.Computability.ArchivePeriod.exists_greatest_gap.

**Theorem 1.2 (The greatest gap lies between the excess of the mean and the bound of the observations).**

$${(\forall p, q, d, tol, k, \left(\left(\left(\left(0 < p \land 0 < q\right) \land 0 < d\right) \land \operatorname{divides}\left(d, p\right)\right) \land \operatorname{divides}\left(d, q\right)\right) \Rightarrow {(\exists b, \operatorname{leastWeight}\left(O, \operatorname{left}\left(k\right), \operatorname{right}\left(k\right)\right) = b \land {(\forall x, {(\exists g, \left(\operatorname{greatest}\left(p, q, d + x, k, g\right) \land \operatorname{min}\left(x, b\right) \le g\right) \land g \le b)})})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ArchiveClock/PrescribedMeanGap.greatest_gap_between_excess_and_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The number b depends on the periods, the tolerances and the step, and not on the mean (d + x) / d. For x at least b the greatest gap equals b.

This is Omega.Computability.ArchivePeriod.fixed_rate_clock_gap_saturates_at_fractional_threshold and Omega.Computability.ArchivePeriod.greatest_gap_iff.

## References

- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/PrescribedMeanGap.greatest_gap_between_excess_and_bound`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/PrescribedMeanGap.greatest_gap_is_least_walk_weight`
