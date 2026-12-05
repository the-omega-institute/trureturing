# The fixed-base inclusive Landau limit

## Abstract

The fixed-base inclusive Landau limit.

**Theorem 1.1 (The fixed-base coefficient at an inclusive cutoff).**

Lean statement: `D5/S3/Weil/ZetaExplicit/LandauFixed/Cutoff.actual_fixed_phase_tendsto`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZetaExplicit/LandauFixed/Cutoff.actual_fixed_phase_tendsto` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a real x>1. Sum exp(i*Im(rho)*log(x)) with analytic multiplicity over all nontrivial zeta zeros with 0<Im(rho)<=H. The sum divided by H tends to -Lambda_R(x)/(2*pi*sqrt(x)), where Lambda_R is the von Mangoldt function extended by zero at noninteger real arguments.

The exact rectangle identity retains the signed main term. On the right edge at real part 2, only the frequency zero survives. The reflected left edge, the fixed bottom, and the square-logarithmic top bound contribute zero after division by H. A zero-free height in [H,H+2] suffices. The transfer to H crosses O(log(H+9)) total multiplicity and includes zeros at the endpoint H.

The frozen riemannHypothesis in D5.S3.Zeros.GRH supplies Re(rho)=1/2, so x^rho is sqrt(x) times the ordinate phase. Gonek's A Note on Landau's Formula, equation (1), gives the fixed-base coefficient. The limit keeps x fixed as H grows.

## References

- Truth anchor: `D5/S3/Weil/ZetaExplicit/LandauFixed/Cutoff.actual_fixed_phase_tendsto`
- Dependency: [D5/S3/Weil/ZetaExplicit/LandauFixed/HeightTransfer](HeightTransfer.md)
- Dependency: [D5/S3/Weil/ZetaExplicit/LandauFixed/Left](Left.md)
- Dependency: [D5/S3/Weil/ZetaExplicit/LandauUniformCutoff](../LandauUniformCutoff.md)
- Dependency: [D5/S3/Zeros/GRH](../../../Zeros/GRH.md)
