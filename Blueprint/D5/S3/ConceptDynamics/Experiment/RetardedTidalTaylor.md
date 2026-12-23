# Common timing shift of a filtered retarded tide

## Abstract

A signed linear timing response and a quadratic remainder for a filtered tide.

**Theorem 1.1 (Signed first-order retarded readout under a common timing shift).**

Lean statement: `D5/S3/ConceptDynamics/Experiment/RetardedTidalTaylor.common_shift_remainder`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Experiment/RetardedTidalTaylor.common_shift_remainder` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The linear approximation multiplies the common phase shift by the filtered readout of the time derivative at the nominal retarded times. Both the spatial integrals and the finite filter sum keep their signs.

For each tap and source point, Taylor's theorem bounds the residual by half the squared shift times a second-derivative envelope on the traversed interval. After spatial integration and summation, the remainder bound is multiplied by the absolute gain and the sum of absolute tap weights.

The compact-source replay encloses the full signed phase slope by exact rational estimates at finite detector distance. A positive time delay corresponds to a negative phase shift and lowers the score in the certified interval.

Independent replay https://github.com/the-omega-institute/trureturing-experiments/pull/1767

## References

- Truth anchor: `D5/S3/ConceptDynamics/Experiment/RetardedTidalTaylor.common_shift_remainder`
- Dependency: [D5/S3/ConceptDynamics/Experiment/RetardedTidalTiming](RetardedTidalTiming.md)
