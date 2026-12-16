# Planar shells in elliptic polar coordinates

## Abstract

Planar shells in elliptic polar coordinates

**Theorem 1.1 (The normalized planar shell limit).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/PolarShell.normalized_planar_cutoff_shell_tendsto`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/PolarShell.normalized_planar_cutoff_shell_tendsto` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Scale the two depth coordinates by √H and √D before passing to polar coordinates. The radial Jacobian in the original coordinates is r/(√H√D).

At a=HD/(H+D) the limiting cap is tangent to the ellipse at one angle. All other angles satisfy the strict cap inequality. The divided radial shell is uniformly bounded, so integration over the angle and the unit threshold parameter gives 16k√a/(G√H) times the level increment.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/PolarShell.normalized_planar_cutoff_shell_tendsto`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/RadialShell](RadialShell.md)
