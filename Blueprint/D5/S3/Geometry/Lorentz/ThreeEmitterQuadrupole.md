# Small-separation collective quadrupole emission

## Abstract

The normalized three-emitter quadrupole Gram has a sharp quartic rate at coalescence.

**Theorem 1.1 (The sharp quartic coefficient).**

Lean statement: `D5/S3/Geometry/Lorentz/ThreeEmitterQuadrupole.min_rate_quartic`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/ThreeEmitterQuadrupole.min_rate_quartic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The overlap is the cosine average with normalized weight five times one plus six times the squared inclination cosine plus its fourth power, divided by thirty-two, on the interval from minus one to one.

For nonzero dimensionless spacing with absolute value at most one, the determinant of the even block divided by the fourth power of spacing differs from 20/441 by at most five twenty-fourths times the squared spacing. Its punctured limit is therefore 20/441. The lower even-mode rate eventually lies below the odd-mode rate. Dividing their minimum by the fourth power gives a limit of 20/1323.

The proof writes the determinant as twice the variance of the cosine, integrates the uniform quadratic approximation and uses the exact angular moments. The even-block trace tends to three. The theorem concerns the defined scalar spectral rates of the identical-transition common-record model. A physical application requires quadrupole calibration and the emission premises.

Experiment https://github.com/the-omega-institute/trureturing-experiments/pull/2135

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/ThreeEmitterQuadrupole.min_rate_quartic`
