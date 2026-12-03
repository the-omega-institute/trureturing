# Calibrated Bell trace envelopes

## Abstract

The literal noncommuting Bell pair supplies both trace transforms and a unique calibrated scalar crossing; the Bayes exponent remains conditional on its physical input.

**Theorem 1.1 (The Petz trace of the actual pair).**

Lean statement: `D5/S3/Quantum/Divergence/Yang/YangCalibratedBell.actualC_eq_petzClosed`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Divergence/Yang/YangCalibratedBell.actualC_eq_petzClosed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the computational basis indexed by 0,1,2,3, τ and ρ have diagonal (7/16,1/16,1/16,7/16). Their only off-diagonal entries are τ₀₃ = τ₃₀ = 3/8, ρ₀₃ = −3i/8 and ρ₃₀ = 3i/8. Both are positive definite with trace one. For every real t, C(t) = Re Tr(τ^(1−t)ρ^t) equals 9/16 + (13^t + 13^(1−t))/32. The two-point functional calculus retains the relative eigenframe when multiplying the powers; it does not replace the pair by commuting spectra.

**Theorem 1.2 (Regularity of the sandwiched matrix trace).**

Lean statement: `D5/S3/Quantum/Divergence/Yang/YangCalibratedBell.actual_trace_regularity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Divergence/Yang/YangCalibratedBell.actual_trace_regularity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Set S(t) = ρ^(−t/(2(1+t))) τ ρ^(−t/(2(1+t))) and Q(t) = Re Tr(S(t)^(1+t)), with real matrix powers from continuous functional calculus. Put D = (3/8) log 13. The actual functions C,Q satisfy TraceRegularity: D > 0; continuity on [0,1]; C(0) = C(1) = Q(0) = 1; C′(0) = −D and Q′(0) = D; and C(t) ≥ 1 − Dt, Q(t) ≥ 1 + Dt for every t ∈ [0,1].

The spectral calculation works on t > −1. Write u = (13/16)^(−t/(1+t)), v = (1/16)^(−t/(1+t)), T = (7/16)(u+v), K = (13/256)uv, and L± = (T ± √(T²−4K))/2. The active two-dimensional block has these positive distinct eigenvalues; the other two eigenvalues are (1/16)v. Hence Q(t) = L+^(1+t) + L−^(1+t) + 1/8. The characteristic polynomial and Hermitian functional calculus establish this identity for the literal matrix trace. Differentiating the active roots gives Q′(0); fixed-sum convexity of powers, the geometric mean bound and exponential tangents give its support line for t ≥ 0.

**Theorem 1.3 (A unique crossing for every positive calibration).**

Lean statement: `D5/S3/Quantum/Divergence/Yang/YangCalibratedBell.actual_unique_crossing`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Divergence/Yang/YangCalibratedBell.actual_unique_crossing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any λ > 0 and j ∈ ℕ, set aⱼ = j(5/24)/λ, H(r) = sup₀≤t≤₁ [1 − C(t) + t(aⱼ₊₁ − r)] and G(r) = sup₀≤t≤₁ [1 − Q(t) + t(r − aⱼ)]. There is exactly one r in (D+aⱼ,D+aⱼ₊₁) with H(r) = G(r). This applies the general attained-envelope theorem to the established trace regularity and the strictly ordered offsets; no sandwiched-trace premise remains.

**Theorem 1.4 (The conditional exponent and its strict interval).**

Lean statement: `D5/S3/Quantum/Divergence/Yang/YangCalibratedBell.actual_bayes_exponent_bridge`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Divergence/Yang/YangCalibratedBell.actual_bayes_exponent_bridge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For λ > 0, j ∈ ℕ and a real sequence β, assume BayesInput with scale M(k) = λ4^k, the actual H,G, endpoints D+aⱼ,D+aⱼ₊₁ and β. There is an interior crossing r with H(r) = G(r) > 0, with r+H(r) also strictly between these endpoints, and −log β(k)/(λ4^k) → r+H(r).

BayesInput retains the separate group-rate estimates on the open interval, positive scale and risk, scale divergence, nonnegative B, both monotonicities, and the dual over all real multipliers. The scalar trace and crossing results do not construct collective tests, record reduction, observed Poisson rates or this physical dual. Those suppliers are separate hypotheses of the conditional exponent application.

## References

- Truth anchor: `D5/S3/Quantum/Divergence/Yang/YangCalibratedBell.actualC_eq_petzClosed`
- Truth anchor: `D5/S3/Quantum/Divergence/Yang/YangCalibratedBell.actual_bayes_exponent_bridge`
- Truth anchor: `D5/S3/Quantum/Divergence/Yang/YangCalibratedBell.actual_trace_regularity`
- Truth anchor: `D5/S3/Quantum/Divergence/Yang/YangCalibratedBell.actual_unique_crossing`
- Dependency: [D5/S3/Estimation/ErrorExponents/AttainedEnvelopeCrossing](../../../Estimation/ErrorExponents/AttainedEnvelopeCrossing.md)
- Dependency: [D5/S3/Quantum/Matrix/TwoPointFunctionalCalculus](../../Matrix/TwoPointFunctionalCalculus.md)
