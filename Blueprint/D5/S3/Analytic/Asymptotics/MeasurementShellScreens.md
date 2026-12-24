# Sharp optical calibration with three area screens

## Abstract

Two symmetric optical kicks certify the sharp three-screen calibration.

**Theorem 1.1 (The midpoint screen minimizes the worst possible error in the area derivative).**

Lean statement: `D5/S3/Analytic/Asymptotics/MeasurementShellScreens.sharp_three_screen_calibration`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/MeasurementShellScreens.sharp_three_screen_calibration` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Free propagation after a thin kick makes the signed area a quadratic in affine distance. Quadratic interpolation recovers its initial derivative. The trace of the optical matrix gives this derivative after multiplication by the true crossing area.

For screens at zero, x and H with zero < x < H, each area reading may have absolute error at most ε. The worst possible slope error is 2Hε divided by x(H−x). For ε > 0 the unique best placement is x=H/2, with error 8ε/H.

Two symmetric kicks with positive area throughout the interval can produce the same three reported values. Their derivatives differ by twice the error bound, which gives a lower bound for every estimator. The crossing area can differ between the two scenarios.

## References

- Truth anchor: `D5/S3/Analytic/Asymptotics/MeasurementShellScreens.sharp_three_screen_calibration`
