# The mean at which the observations alone determine the greatest gap

## Abstract

The least common mean at which the greatest cost difference of two periodic clocks reaches the bound given by the observations, in both directions.

Two clocks run on one action, and every step has a positive integer charge. The starts return after p and after q steps, and both clocks have the mean charge t / d, where d divides p and q. At every step i < p + q - gcd(p, q) the accumulated charges of the two clocks differ by at most tol(i). For given d and tol, greatest(p, q, t, k, g) says that g is the greatest value, over all such pairs of clocks with states in the lowest universe, of the charge of the clock of period p after k steps minus the charge of the clock of period q.

left(k) and right(k) are the phases of the two clocks at the step k. In the graph O the two phases of an observed step i are joined in both directions with the weight tol(i), and the two initial phases are joined with the weight 0. bound(k, b) says that b is the least weight of a walk in O between left(k) and right(k). The means are written (d + x) / d with a natural number x.

**Theorem 1.1 (One bound and a least mean for each direction).**

$${(\forall p, q, d, tol, k, \left(\left(\left(\left(0 < p \land 0 < q\right) \land 0 < d\right) \land \operatorname{divides}\left(d, p\right)\right) \land \operatorname{divides}\left(d, q\right)\right) \Rightarrow {(\exists b, u, w, \left(\operatorname{bound}\left(k, b\right) \land {(\forall x, b \le \operatorname{quotient}\left(\operatorname{gcd}\left(p, q\right), d\right) \cdot x \Rightarrow \left(u \le x \land w \le x\right))}\right) \land {(\forall x, \left(\operatorname{atMost}\left(k, x, b\right) \land \left(u \le x \Leftrightarrow \operatorname{greatest}\left(p, q, d + x, k, b\right)\right)\right) \land \left(w \le x \Leftrightarrow \operatorname{greatest}\left(q, p, d + x, k, b\right)\right))})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ArchiveClock/GapSaturation.thresholds_in_both_directions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

atMost(k, x, b) says that for the mean (d + x) / d the charges of the two clocks after k steps differ by at most b, for every admissible pair. The numbers u and w are the least excesses at which the clock of period p, or the clock of period q, can be ahead by the full bound. The theorem does not say that they are equal.

This is Omega.Computability.ArchivePeriod.clock_gap_thresholds_both_directions.

**Theorem 1.2 (The sufficient condition cannot be weakened).**

$${(\forall p, q, d, b, \left(\left(\left(\left(\left(0 < p \land 0 < q\right) \land 2 < p + q\right) \land 0 < d\right) \land \operatorname{divides}\left(d, p\right)\right) \land \operatorname{divides}\left(d, q\right)\right) \Rightarrow {(\exists tol, k, \operatorname{scaledBound}\left(d, k, d \cdot b\right) \land {(\forall x, \operatorname{greatest}\left(p, q, d + x, k, b\right) \Leftrightarrow b \le \operatorname{quotient}\left(\operatorname{gcd}\left(p, q\right), d\right) \cdot x)})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ArchiveClock/GapSaturation.sufficient_condition_is_sharp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

scaledBound(d, k, d b) says that d b is the least weight of a walk between the two phases when every tolerance is multiplied by d. The tolerances and the step depend on b. When both periods are 1 the two clocks agree at every step, which is why this case is excluded.

This is Omega.Computability.ArchivePeriod.rationalGap_gcd_saturation_sharp and Omega.Computability.ArchivePeriod.greatest_gap_iff.

**Theorem 1.3 (A criterion for the least mean that uses only the observations).**

$${(\forall p, q, d, tol, k, \left(\left(\left(\left(0 < p \land 0 < q\right) \land 0 < d\right) \land \operatorname{divides}\left(d, p\right)\right) \land \operatorname{divides}\left(d, q\right)\right) \Rightarrow {(\exists b, u, \operatorname{bound}\left(k, b\right) \land {(\forall x, \left(u \le x \Leftrightarrow \operatorname{greatest}\left(p, q, d + x, k, b\right)\right) \land \left(u \le x \Leftrightarrow {(\forall m, c, \operatorname{walk}\left(\operatorname{gcd}\left(p, q\right) \cdot m, c\right) \Rightarrow b \le c + \operatorname{quotient}\left(\operatorname{gcd}\left(p, q\right), d\right) \cdot m \cdot x)}\right))})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ArchiveClock/GapSaturation.threshold_from_counted_walks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

walk(n, c) says that some walk from right(k) to left(k) uses edges of O with the total weight c and exactly n steps from a phase to the preceding phase of the same clock. The criterion does not mention the charges.

This is Omega.Computability.ArchivePeriod.fixed_rate_clock_gap_threshold_exact and Omega.Computability.ArchivePeriod.greatest_gap_iff.

## References

- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/GapSaturation.sufficient_condition_is_sharp`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/GapSaturation.threshold_from_counted_walks`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/GapSaturation.thresholds_in_both_directions`
