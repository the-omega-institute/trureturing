# Cubic displacement from the quadratic Nyman balance

## Abstract

Cubic displacement from the quadratic Nyman balance

**Theorem 1.1 (Identify the cubic term in the actual integral balance).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.quadratic_gap_integral_error`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.quadratic_gap_integral_error` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take 0 < p < q and x ≤ 1/2. Write a = 1−x, S = p²+q², N = pq(p+q), and M and K for the first-order and cubic gap masses of (p,q). Let I(x) be the scaled integral and B(x) the two-term approximation to N I(x). The difference I(x) − B(x)/N is 4/π times the integral of Q(u) R₂(a,u²) over u > 0, where Q(u) = u⁴/((u²+p²)(u²+q²)). Write Cⱼ(a) = Rⱼ(a,0) and Jⱼ(a) for 4/π times the integral of Rⱼ(a,u²) over u > 0. Define B₂(x) = B(x) + N [J₂(a) − 2 C₂(a) M + J₃(a) S]. Then E = C₃(a) K − (B₂(x) − N I(x))/N satisfies 0 ≤ E ≤ J₄(a) S².

**Theorem 1.2 (Read the normalized cubic imbalance at an actual zero).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.cubic_gap_balance_limit`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.cubic_gap_balance_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix k and let t tend to 0 from the right. Assume q(t) tends to zero and eventually 0 < p(t) < q(t), z(t) lies in (0,1−q(t)²), and the order-k residual derivative at z(t) vanishes for sampling depths 1, 1−p(t)², and 1−q(t)². An eligible zero forces k to be odd. At such a zero the scaled pole numerator P̃ satisfies P̃(z)/z^(k+2) = I(z). Then (B₂(z) − N P̃(z)/z^(k+2))/(N K) tends to C₃(1). Partial fractions give K = 2(q⁵−p⁵)/(q²−p²) ≥ 2q³. The quartic error divided by K is bounded by a constant times q.

**Theorem 1.3 (Existence and uniqueness for the quadratic truncation).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.eventually_unique_quadratic_gap_root`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.eventually_unique_quadratic_gap_root` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix k and let t tend to 0 from the right, with q(t) tending to zero and eventually 0 < p(t) < q(t). With λ = N^(1/(k+2)) and c = (2(k+1))^(1/(k+2)), set F₂(y) = y^(k+2) B₂(λ y) − P̃(λ y). On the rescaled interval [c/2, 3c/2], the two-term balance has a uniform positive secant lower bound. The correction at the moving depth is uniformly Lipschitz and is multiplied by N tending to zero. The corrected balance is eventually continuous and strictly increasing, and its limiting values at the two ends have opposite signs. The root lies in the open interval and is unique on the closed interval.

**Theorem 1.4 (The signed displacement at the cubic gap scale).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.cubic_gap_root_displacement`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.cubic_gap_root_displacement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the actual-zero hypotheses above, take any w that eventually satisfies F₂(w) = 0 and w in [c/2, 3c/2]. Then (z − λ w)/(λ N K) tends to c C₃(1)/(2(k+2)). The actual and truncated roots both tend to c in rescaled coordinates. The secant of the two-term balance tends to 2(k+2)c^(k+1), and the secant contribution of the quadratic correction tends to zero. At the rescaled actual zero, multiplying the pole imbalance by (z/λ)^(k+2) gives the limit c^(k+2) C₃(1) after division by N K. Dividing by the positive limiting slope gives the stated displacement.

**Theorem 1.5 (Existence and uniqueness for the cubic truncation).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.eventually_unique_cubic_gap_root`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.eventually_unique_cubic_gap_root` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix k and let t tend to zero from the right, with q(t) tending to zero and eventually 0 < p(t) < q(t). Define B₃(x) = B₂(x) − N C₃(1−x) K and F₃(y) = y^(k+2) B₃(λ y) − P̃(λ y). The additional term retains a uniform Lipschitz bound before multiplying by N. The same positive secant estimate and the endpoint signs give an eventual root in (c/2, 3c/2) that is unique in [c/2, 3c/2].

**Theorem 1.6 (The signed displacement at the fourth-order gap scale).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.quartic_gap_root_displacement`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.quartic_gap_root_displacement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the actual-zero hypotheses above, take a family w that eventually solves F₃(w) = 0 in [c/2, 3c/2]. Put h₂ = p⁴+p²q²+q⁴. Then (z − λ w)/(λ N h₂) tends to −c J₄(1)/(2(k+2)). At the actual zero B₃(z) − N P̃(z)/z^(k+2) = −N A₂, where A₂ is the fourth-order integral residual at depth 1−z. The normalized numerator in rescaled coordinates tends to −c^(k+2) J₄(1). Both rescaled roots tend to c. The secant tends to 2(k+2)c^(k+1), with a vanishing contribution from the correction. The limit applies even when the gap ratio has no limit.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.cubic_gap_balance_limit`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.cubic_gap_root_displacement`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.eventually_unique_cubic_gap_root`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.eventually_unique_quadratic_gap_root`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.quadratic_gap_integral_error`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.quartic_gap_root_displacement`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanCubicGapDefect](NymanCubicGapDefect.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanDepthRemainderComparison](NymanDepthRemainderComparison.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanHigherGapCorrections](NymanHigherGapCorrections.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanTruncatedBalanceDisplacement](NymanTruncatedBalanceDisplacement.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanVaryingEndpointThresholdCorrection](NymanVaryingEndpointThresholdCorrection.md)
