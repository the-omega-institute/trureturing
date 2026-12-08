# Spatial timing shifts of a filtered retarded tide

## Abstract

An attained linear timing endpoint and an integrated quadratic error for a spatial phase field.

**Theorem 1.1 (Sharp linear envelope under spatial timing shifts).**

Lean statement: `D5/S3/ConceptDynamics/Experiment/RetardedSpatialTiming.spatial_shift_envelope`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Experiment/RetardedSpatialTiming.spatial_shift_envelope` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each source point contributes one local filtered readout, with all signed taps using the same phase shift at that point. The greatest first-order score change is the phase radius times the integral of the absolute local slope. A measurable representative of the slope yields a sign field that attains this endpoint.

The nonlinear discrepancy from the first-order response is bounded by half the squared radius times the integral of the local curvature envelope. The hypotheses include integrability of the shifted readouts for the allowed measurable fields.

The continuum replay bounds the integral of the local signed slope at finite radius and verifies an explicit slab field for the nonlinear lower bound. The spatial shifts represent retarded sampling or path errors.

Independent replay https://github.com/the-omega-institute/trureturing-experiments/pull/1787

## References

- Truth anchor: `D5/S3/ConceptDynamics/Experiment/RetardedSpatialTiming.spatial_shift_envelope`
- Dependency: [D5/S3/ConceptDynamics/Experiment/RetardedTidalTaylor](RetardedTidalTaylor.md)
