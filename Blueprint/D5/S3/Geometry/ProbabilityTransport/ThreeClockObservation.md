# Adaptive observations of a three-clock probability table

## Abstract

At most 53 adaptive population means leave indistinguishable preparations arbitrarily close to every positive joint table.

**Theorem 1.1 (Nonidentifiability with at most 53 scalar readings).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/ThreeClockObservation.adaptive_readings_not_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/ThreeClockObservation.adaptive_readings_not_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A preparation assigns probabilities to the 64 states of three four-point clocks. Each one-coordinate marginal is uniform. After any list of previous readings, the protocol chooses one real coefficient for each state and reports its exact expectation under the same preparation. The coefficient rule need not be continuous.

Follow the protocol's realized history at any strictly positive legal table. Its at most 53 linear functionals, the total mass, and three nonbase marginals on each coordinate give at most 63 constraints in 64 real unknowns. The remaining marginals follow from the total mass. Scale a nonzero joint-kernel direction by the smaller of the desired radius and the least cell mass, divided by one plus the sum of its absolute entries. Adding it gives a distinct positive legal table within the prescribed error in every cell. Induction on the history shows that the protocol chooses the same functionals and receives the same values.

The uniform base table gives an unconditional pair of indistinguishable legal tables. Any deterministic stopping decision based only on this history is the same in both preparations. The first-prime application uses exact calibrated population means for a single joint preparation. The existence of 54 stable settings requires a separate estimate for the calibrated spectral response.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/ThreeClockObservation.adaptive_readings_not_injective`
