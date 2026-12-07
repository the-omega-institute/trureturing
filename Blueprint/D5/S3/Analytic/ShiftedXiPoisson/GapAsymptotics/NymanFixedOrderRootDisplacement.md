# Root displacement at every fixed Nyman truncation order

## Abstract

Root displacement at every fixed Nyman truncation order

**Theorem 1.1 (The two-gap integer moment).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanFixedOrderRootDisplacement.pairMoment_formula`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanFixedOrderRootDisplacement.pairMoment_formula` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For r ≥ 0 and 0 ≤ p < q, the factorial-normalized integer moment hᵣ is (q^(2r+2) − p^(2r+2))/(q² − p²). Induct on the remainder recurrence and recover the moment by taking the half-line variable to infinity.

**Theorem 1.2 (The two-gap half-line deficit mass).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanFixedOrderRootDisplacement.pairHalfIntegerMass_formula`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanFixedOrderRootDisplacement.pairHalfIntegerMass_formula` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the same r and ordered gaps, Kᵣ is 2(q^(2r+3) − p^(2r+3))/(q² − p²). Integrate the signed difference of the two weighted Cauchy tails with factor 4/π.

**Theorem 1.3 (The normalized remainder for coalescing gaps).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanFixedOrderRootDisplacement.pairResidual_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanFixedOrderRootDisplacement.pairResidual_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a positive depth a, a natural depth exponent m, r ≥ 1, and 0 ≤ p < q, the normalized remainder satisfies 0 ≤ Jᵣ₊₂(a) − Aᵣ/hᵣ ≤ Cᵣ₊₂(a) · (2r+3)q/(r+1), where Cⱼ(a) is the corresponding depth remainder at zero and Jⱼ(a) is its integral mass. Cauchy's mean value theorem bounds the moment ratio Kᵣ/hᵣ before the nodes coalesce.

**Theorem 1.4 (Existence and uniqueness for each finite truncation).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanFixedOrderRootDisplacement.eventually_unique_higher_truncated_gap_root`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanFixedOrderRootDisplacement.eventually_unique_higher_truncated_gap_root` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix natural numbers k and r, put m = k+1 and d = k+2, and let t tend to zero from the right. Suppose q tends to zero and eventually 0 < p < q. Write N = pq(p+q), λ = N^(1/d) and c = (2m)^(1/d). At a = 1−x, start with B₀ = 2a^(−m) − 2pq[2a^(−m) + ma^(−m−1)] and add N times the sum of hⱼJⱼ₊₂ − Cⱼ₊₂Kⱼ over j < r. For r = 0 the sum is empty. With B the resulting integral approximation and P̃ the exact pole numerator, the balance y^d B(λy) − P̃(λy) eventually has an interior root in (c/2,3c/2), unique throughout [c/2,3c/2].

**Theorem 1.5 (The signed displacement from the finite truncation).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanFixedOrderRootDisplacement.higher_gap_root_displacement`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanFixedOrderRootDisplacement.higher_gap_root_displacement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the same gap-path hypotheses with r ≥ 1, let z eventually be an order-k derivative zero in (0,1−q²) for sampling depths 1, 1−p² and 1−q². Let w eventually be a root of the truncated balance in the closed band. Then (z−λw)/(λNhᵣ) tends to −c Jᵣ₊₂(1)/(2d). At z the exact pole leaves the normalized integral error −Aᵣ/hᵣ at depth 1−z. Both rescaled points approach c, and the limiting secant is 2d c^(d−1). The estimate applies when p/q oscillates.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanFixedOrderRootDisplacement.eventually_unique_higher_truncated_gap_root`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanFixedOrderRootDisplacement.higher_gap_root_displacement`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanFixedOrderRootDisplacement.pairHalfIntegerMass_formula`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanFixedOrderRootDisplacement.pairMoment_formula`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanFixedOrderRootDisplacement.pairResidual_bound`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanCorrectedBalance](NymanCorrectedBalance.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement](../NymanCubicRootDisplacement.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanDepthRemainderComparison](../NymanDepthRemainderComparison.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanHigherGapCorrections](../NymanHigherGapCorrections.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanQuantitativeGapError](../NymanQuantitativeGapError.md)
