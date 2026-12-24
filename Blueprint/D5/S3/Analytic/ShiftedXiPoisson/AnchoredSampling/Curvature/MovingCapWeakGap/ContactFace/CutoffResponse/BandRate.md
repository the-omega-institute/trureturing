# Rate for a clipped planar shell

## Abstract

Rate for a clipped planar shell

**Theorem 1.1 (Linear error for a clipped planar shell).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/BandRate.normalized_planar_cutoff_shell_rate`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/BandRate.normalized_planar_cutoff_shell_rate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the disk Hq₁²+Dq₂²≤R², integrate the planar weight on b₁≤F<b₂ and q₁−q₂≤(x₂−x₁)/d, averaging the slice parameter over [0,1]. Divide the resulting integral by b₂−b₁. The radius bracket, radial slope and weight estimates give an error proportional to e on each fully retained radial interval.

The upper level lies at most Bt² above p. At a cap crossing, the assumed quadratic growth about the face coordinate m allows a shift of Jt². The crossing point is therefore within normalized tangential distance t√((B+J)/κ) of the face minimizer. The corresponding angular measure is O(t), and t≤e lets the clipped contribution enter the same bound.

The exact elliptic Jacobian is r/(√H√D). The angular integral of the leading normalized radial density is 16k√a/(G√H), and the conclusion bounds the absolute error by the sum of the explicit radial and angular constants times e.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/BandRate.normalized_planar_cutoff_shell_rate`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/PolarShell](PolarShell.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/RadialShell](RadialShell.md)
