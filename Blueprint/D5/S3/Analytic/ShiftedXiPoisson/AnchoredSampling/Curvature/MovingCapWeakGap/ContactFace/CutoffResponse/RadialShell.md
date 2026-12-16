# Weighted radial shells

## Abstract

Weighted radial shells

**Theorem 1.1 (A shrinking shell with a cap constraint).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/RadialShell.normalized_clipped_quadratic_shell_tendsto`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/RadialShell.normalized_clipped_quadratic_shell_tendsto` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The radial energy and its derivative converge uniformly to r² and 2r on a bounded interval. At a positive limiting level a, both ends of the shell tend to √a. A cap inequality that is strict at √a eventually includes or excludes the entire shell.

Divide the shell integral by the spacing parameter. Its limit is the weight at √a times the limiting level increment divided by 2√a when the cap includes the shell.

**Theorem 1.2 (Uniform bound for the clipped shell).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/RadialShell.normalized_clipped_quadratic_shell_le`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/RadialShell.normalized_clipped_quadratic_shell_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Near a positive limiting level a, the lower radial slope bounds the diameter of any clipped shell by the level separation divided by that slope. A uniform bound on its weight then bounds the normalized integral.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/RadialShell.normalized_clipped_quadratic_shell_le`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/RadialShell.normalized_clipped_quadratic_shell_tendsto`
