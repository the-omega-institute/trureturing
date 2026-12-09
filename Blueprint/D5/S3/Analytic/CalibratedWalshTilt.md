# Unique stationary setting for the symmetric Walsh detector

## Abstract

Every symmetric detector angle has a unique stationary Walsh rotation.

**Theorem 1.1 (Every calibrated detector dot product fixes the rotation).**

Lean statement: `D5/S3/Analytic/CalibratedWalshTilt.unique_calibrated_walsh_tilt`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/CalibratedWalshTilt.unique_calibrated_walsh_tilt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Shift the physical rotation t by one, giving x in [0,2/3]. The stationary contributions N and D for the difference and sum directions give the calibrated dot product (N−D)/(N+D). The denominator is positive on the entire interval.

The quotient derivative has an explicit polynomial certificate. Its numerator has a positive constant term and otherwise consists of nonnegative powers and a positive multiple of x⁹(8−x). This proves strict increase on the closed interval.

The endpoint dot products are zero and one, so continuity gives a setting for every physical c. Strict increase gives uniqueness. The equivalent balance equation is (1+c)D=(1−c)N. The restriction on c is necessary because the angle map covers exactly the unit interval on the physical rotation domain.

## References

- Truth anchor: `D5/S3/Analytic/CalibratedWalshTilt.unique_calibrated_walsh_tilt`
