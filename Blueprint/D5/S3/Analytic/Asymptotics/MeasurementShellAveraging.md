# Averaged energy of a Gaussian measurement shell

## Abstract

Gaussian radial and angular integrals certify negative averaged energy for a measurement shell.

**Theorem 1.1 (Together the bulk and shell integrals have a strictly negative upper bound).**

Lean statement: `D5/S3/Analytic/Asymptotics/MeasurementShellAveraging.gaussian_measurement_shell_negative`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/MeasurementShellAveraging.gaussian_measurement_shell_negative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The linearized static source uses two Gaussian packets of width 1/20 with separation parameter L and equal Born weights. The chosen Minkowski ray has impact 3/10 and crosses at radius 1/2. Its normalized integral is the ordinary column plus the density and pressure terms of the shell.

Integrating a quadratic lower bound on a shorter interval controls the radial Gaussian mass. Pointwise comparison controls the angular correction by that mass. The distant-packet factor and the bulk column give an analytic comparison for all L and a uniform bound when 199L²≥32.

For 199L²≥32 the total divided by the common positive density scale is at most −2445896377/34359738368000. This estimate applies to the explicitly prescribed weak-field integral from Fedida and Kent, arXiv:2611.24227v1, equations 287–289.

## References

- Truth anchor: `D5/S3/Analytic/Asymptotics/MeasurementShellAveraging.gaussian_measurement_shell_negative`
