# A two-readout contrast for a common clock offset

## Abstract

Two calibrated readouts give an exact scalar contrast interval.

**Theorem 1.1 (Exact attainable interval of a clock-calibrated contrast).**

Lean statement: `D5/S3/ConceptDynamics/Experiment/CalibratedClockContrast.contrast_interval_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Experiment/CalibratedClockContrast.contrast_interval_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Weight the first readout by the nominal second clock tangent and subtract the second readout times the nominal first tangent. This cancels the shared nominal timing term. The remaining interval is centered on the same contrast of the two signal readings.

The interval radius adds two allowances. Timing calibration contributes the shared phase cap times the absolute-weighted calibration bounds. Additive readout errors contribute their absolute-weighted bounds. Aligned calibration errors and scaled phase and residual values attain every scalar value in the interval.

The continuum replay compares two calibrated tides in the conserved shear model. It bounds both the signed contrast and the two-dimensional reading map over specified phase ranges.

Independent replay https://github.com/the-omega-institute/trureturing-experiments/pull/1820

## References

- Truth anchor: `D5/S3/ConceptDynamics/Experiment/CalibratedClockContrast.contrast_interval_iff`
