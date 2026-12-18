# Recovery lower bounds from disjoint triples

## Abstract

Disjoint triples in a prescribed carrier realize a proper-time recovery lower bound.

**Theorem 1.1 (Two laws on the prescribed carrier).**

Lean statement: `D5/S3/Analytic/Interpolation/SeparatedTripleRecovery.exists_recovery_pair_of_separated_triples`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Interpolation/SeparatedTripleRecovery.exists_recovery_pair_of_separated_triples` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On [a,b] with a > 0 let the prescribed carrier contain a base point and finitely many triples. In cell i the two half lengths are at least d_i/8 for d_i > 0, and the whole length is at most d_i. The cells include their left endpoint and exclude their right endpoint and are pairwise disjoint. Assign nonnegative masses m_i summing to at most one. Require m_i d_i/a ≤ ε for each cell and ε ≥ 0.

Let the moment readout at all three points of cell i be at most c_i. Its value at the base point must be nonnegative. The base value plus the sum of m_i c_i is at most M. A real weight is integrable on each cell and bounded below there by a nonnegative j_i.

There are two probability laws carried by the prescribed set on which the moment readout is integrable and its integral is at most M. Their survival curves differ by at most ε at every threshold. The weighted absolute difference of the ordinary tails is integrable on [a,b], and its integral is at least the sum of m_i j_i a d_i/(32 b).

The two endpoint atoms match the middle atom in inverse-weighted mass and first moment. This keeps each survival discrepancy within its own cell. The weighted tail integrals add over the disjoint cells. Both laws put their unused mass at the base point.

## References

- Truth anchor: `D5/S3/Analytic/Interpolation/SeparatedTripleRecovery.exists_recovery_pair_of_separated_triples`
- Dependency: [D5/S3/Analytic/Interpolation/FirstTransitionStability](FirstTransitionStability.md)
