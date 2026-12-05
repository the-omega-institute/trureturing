# The fixed-base inclusive Landau limit

## Abstract

The fixed-base inclusive Landau limit.

**Theorem 1.1 (The fixed-base coefficient at an inclusive cutoff).**

Lean statement: `D5/S3/Weil/ZetaExplicit/LandauFixed/Cutoff.actual_fixed_phase_tendsto`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZetaExplicit/LandauFixed/Cutoff.actual_fixed_phase_tendsto` (`✓ std3`). ∎

*Citation.* Steven M. Gonek (1985). *A Formula of Landau and Mean Values of ζ(s)*. URL: <https://www.sas.rochester.edu/mth/people/faculty/gonek-steve/assets/pdf/8-landau-form.pdf>.

*Commentary.*

Fix a real x>1. Sum exp(i*Im(rho)*log(x)) with analytic multiplicity over all nontrivial zeta zeros with 0<Im(rho)<=H. The sum divided by H tends to -Lambda_R(x)/(2*pi*sqrt(x)), where Lambda_R is the von Mangoldt function extended by zero at noninteger real arguments.

The exact rectangle identity retains the signed main term. On the right edge at real part 2, only the frequency zero survives. The reflected left edge, the fixed bottom, and the top contribute zero after division by H. Choose a zero-free height in [H,H+2] with the square-logarithmic horizontal bound. The transfer to H crosses O(log(H+9)) total multiplicity and includes zeros at the endpoint H.

The frozen riemannHypothesis in D5.S3.Zeros.GRH locates the zeros inside the rectangle, supports the boundary estimates and gives x^rho as sqrt(x) times the ordinate phase. Equation (1) on printed page 92 of Gonek gives the fixed-base coefficient for the sum of powers. The limit keeps x fixed as H grows.

## References

- Truth anchor: `D5/S3/Weil/ZetaExplicit/LandauFixed/Cutoff.actual_fixed_phase_tendsto`
- Dependency: [D5/S3/Weil/ZetaExplicit/LandauFixed/HeightTransfer](HeightTransfer.md)
- Dependency: [D5/S3/Weil/ZetaExplicit/LandauFixed/Vertical](Vertical.md)
- Dependency: [D5/S3/Weil/ZetaExplicit/LandauUniformCutoff](../LandauUniformCutoff.md)
- Dependency: [D5/S3/Zeros/GRH](../../../Zeros/GRH.md)
