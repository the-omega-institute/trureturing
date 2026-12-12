# Projective pin-arc comparison

## Abstract

An ordered pin-arc competitor bounds the five-face action.

**Theorem 1.1 (An ordered competitor).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ProjectiveArc/PositiveWeightComparison.action_pinArc_comparison`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ProjectiveArc/PositiveWeightComparison.action_pinArc_comparison` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For unit vectors use the projective angle arccos |⟨p,q⟩| and defect sin² of that angle. Take orthonormal e,f and let q(t) = cos(t)e + sin(t)f with endpoints q(0), q(δ), where 0 ≤ δ ≤ π/2. For d equal to the separation of v and w, the competitor has 0 ≤ t_v ≤ t_u ≤ t_w ≤ δ and t_w − t_v = min(d,δ). Its cost is no larger than the original cost when the four comparison weights are positive and the middle weight is nonnegative. The comparison is strict if d > δ, if angle(A,v) + d + angle(w,B) > δ, or if angle(v,u) + angle(u,w) > d.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ProjectiveArc/PositiveWeightComparison.action_pinArc_comparison`
