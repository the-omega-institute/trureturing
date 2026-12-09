# A uniform expansion at the weighted transition

## Abstract

Cost of the actual outer-root displacement

**Theorem 1.1 (Penalty on the actual clipping scale).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedActualCapPenalty.weighted_actual_cap_penalty`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedActualCapPenalty.weighted_actual_cap_penalty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix positive anchor and inner tolerances α and β. For every 0 < t ≤ 1 and δ ≤ α, choose a minimizing design (x,v) for the original weighted cost over 0 < x < v ≤ 1 at outer tolerance α − δ. Write mₜ(δ) for its attained value and q(δ) = √(1 − v₁(δ)) for its outer root at scale one. Let x₀ be the inner depth at (1,0). Put s = 1 − x₀, D = 4A(x₀) + α(2 − x₀), C = s/D and K = (4 − x₀)D/s², where A is the scale-one inner cost function.

Write d = max(√(1 − t) − q(δ),0) and δ₋ = max(−δ,0). As (t,δ) approaches (1,0) within the legal domain, mₜ(δ)/t³ − m₁(δ) equals (K/2)d² + KCδ₋d with remainder o(d² + δ₋d). The remainder bound includes d = 0, where the two normalized values are equal.

Both normalized values come from the same reduced cost at outer roots q and q + d. Its derivative at q vanishes for small positive δ. For δ ≤ 0 the scale-one root is q = 0. There the derivative of the analytic extension in the root variable is δ₋ times (4 − x)/(1 − x) at the optimizing inner depth x. The extension agrees with the reduced cost at nearby legal nonnegative roots. The coefficient tends to KC. Taylor's formula on the segment between the two actual roots gives the quadratic term and the uniform error bound.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedActualCapPenalty.weighted_actual_cap_penalty`
- Dependency: [D5/S3/Analytic/Asymptotics/StationarySliceTaylor](../../Asymptotics/StationarySliceTaylor.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedMovingScalePenalty](WeightedMovingScalePenalty.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedQuadraticCapPenalty](WeightedQuadraticCapPenalty.md)
