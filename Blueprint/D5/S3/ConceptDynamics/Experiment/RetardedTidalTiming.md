# Timing error of a filtered retarded tide

## Abstract

The filtered retarded tide under common and spatially varying timing errors.

**Theorem 1.1 (Retarded readout under source timing errors).**

Lean statement: `D5/S3/ConceptDynamics/Experiment/RetardedTidalTiming.timing_error`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Experiment/RetardedTidalTiming.timing_error` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Sample a Bochner-integrable retarded spatial response using finitely many signed taps. If the timing offset is common to every source point, the entire filtered readout translates by that offset.

For a spatial offset, use a derivative envelope on each local segment between the original and shifted retarded times. The absolute readout change is bounded by the integral of path weight times derivative envelope times absolute offset, multiplied by the absolute gain and the sum of absolute tap weights.

In the linearized cross-tide model the integrand uses two time derivatives of the cross stress, so a timing envelope controls its third time derivative. A common translation preserves source conservation. Reinterpreting spatially shifted samples as a new stress tensor introduces spatial derivatives of the offset in the divergence.

The finite-distance replay evaluates the normalized cross tide and uses an analytic derivative bound for its timing allowance. The threshold comparison also requires the nominal score distribution.

Independent replay https://github.com/the-omega-institute/trureturing-experiments/pull/1754

## References

- Truth anchor: `D5/S3/ConceptDynamics/Experiment/RetardedTidalTiming.timing_error`
