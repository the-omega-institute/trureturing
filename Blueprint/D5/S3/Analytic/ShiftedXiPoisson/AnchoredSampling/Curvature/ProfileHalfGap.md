# Optimal half-gap of the centered weak-gap profile

## Abstract

Determine the optimal half-gap of the centered weak-gap profile

**Theorem 1.1 (Unique optimizer and sharp dependence on the cap offset).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/ProfileHalfGap.centered_profile_optimizer`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/ProfileHalfGap.centered_profile_optimizer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let A, b, D be positive and w real. Write x₊ = max(0,x), k = (3b/(2A))^(1/5), and F_w(y) = Ay² + b/y³ + D((y−w)₊²−(−w)₊²) for y > 0. There is a curve z with 0 < z(w) ≤ k and 2z(w)⁴(Az(w)+D(z(w)−w)₊) = 3b. The value F_w(z(w)) is the scalar infimum. For every y > 0, F_w(y)−F_w(z(w)) ≥ A(y−z(w))². If y ≤ k, the bound improves to 5A(y−z(w))².

For w ≥ k the minimizer equals k. For w < k it lies strictly between max(0,w) and k. If w₁ ≤ w₂ then 0 ≤ z(w₂)−z(w₁) ≤ D(w₂−w₁)/(5A+D). Any constant L that bounds z(w₂)−z(w₁) by L(w₂−w₁) for all ordered offsets satisfies L ≥ D/(5A+D).

The continuous stationarity expression is strictly increasing on nonnegative half-gaps. Its values at zero and k bracket 3b. Subtract the tangent expressions for the inverse cube and the squared positive part at the root to leave a nonnegative remainder and the term A(y−z(w))². On (0,k], the pole remainder contributes a further 4A(y−z(w))².

For two roots in (0,k], the stationary pole 3b/z⁴ decreases by at least 8A times their separation. The linear term contributes the remaining 2A, and the radial term compares the two offsets. For sharpness, solve the active branch for w in terms of z and take secants to z=k from the left.

The quadratic term gives the global distance estimate and a finite interior scale k. With b=0 and w≥0, the infimum is approached at zero. With D=0, the minimizer is k at every offset. The distance bound compares scalar profile values. Its use for Hessian samples requires a lower comparison with this profile.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/ProfileHalfGap.centered_profile_optimizer`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/AllPathWeakGap](AllPathWeakGap.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/SaturatedMovingCapWeakGap](SaturatedMovingCapWeakGap.md)
