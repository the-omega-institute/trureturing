# Attained envelopes and their crossing

## Abstract

Compact affine envelopes have a unique crossing under opposite supporting tangents; separate group rates and a multiplier dual imply a conditional Bayes exponent.

**Theorem 1.1 (An optimizer on the closed tilt interval).**

Lean statement: `D5/S3/Estimation/ErrorExponents/AttainedEnvelopeCrossing.exists_optimizer`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/ErrorExponents/AttainedEnvelopeCrossing.exists_optimizer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a real function F continuous on [0,1], define score(F,x,t) = 1 − F(t) + tx and rate(F,x) as its supremum over t ∈ [0,1]. For every real x an actual tilt attains this supremum. Compactness also gives continuity in x. Assume F(0) = 1. The rate is nonnegative. If F(t) ≥ 1 + dt for t ∈ [0,1], the rate is zero for x ≤ d. If F has derivative d at zero and x > d, some positive tilt gives a positive score. Whenever the rate is positive, an attaining tilt is positive, so increasing x strictly increases the rate.

**Theorem 1.2 (The unique interior crossing).**

Lean statement: `D5/S3/Estimation/ErrorExponents/AttainedEnvelopeCrossing.unique_crossing`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/ErrorExponents/AttainedEnvelopeCrossing.unique_crossing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let C,Q be continuous on [0,1], with C(0) = C(1) = Q(0) = 1. TraceRegularity also requires D > 0, C′(0) = −D, Q′(0) = D, and the support inequalities C(t) ≥ 1 − Dt and Q(t) ≥ 1 + Dt throughout [0,1]. Put H(r) = rate(C,a₁ − r) and G(r) = rate(Q,r − a₀). For any real a₀ < a₁ there is exactly one r in (D + a₀,D + a₁) satisfying H(r) = G(r). The endpoint values have opposite signs for G − H, and the positive envelopes are strictly monotone in opposite directions.

**Theorem 1.3 (A strict upper bound at every interior point).**

Lean statement: `D5/S3/Estimation/ErrorExponents/AttainedEnvelopeCrossing.H_strict_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/ErrorExponents/AttainedEnvelopeCrossing.H_strict_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under TraceRegularity, r < D + a₁ implies H(r) < D + a₁ − r. At an attained tilt t < 1, the supporting-line estimate leaves the positive margin (1 − t)(D + a₁ − r). At t = 1, C(1) = 1 and D > 0 give strictness. Thus for any r ∈ (D + a₀,D + a₁), the exponent r + H(r) lies in the same open interval; positivity supplies its strict lower bound.

**Theorem 1.4 (The conditional logarithmic Bayes limit).**

Lean statement: `D5/S3/Estimation/ErrorExponents/AttainedEnvelopeCrossing.bayes_exponent_limit`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/ErrorExponents/AttainedEnvelopeCrossing.bayes_exponent_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume TraceRegularity and an interior crossing r⋆. BayesInput supplies positive scales M(k) tending to infinity, positive β(k), nonnegative B(r,k), and separate exponential rates H(r),G(r) for A(r,k),B(r,k) at every interior r. ExpRate means the two exponential inequalities with every fixed positive slack, eventually in k.

The input further requires A − B to be monotone in r, exp(−rM(k))A(r,k) to be antitone, and β(k) to be the least upper bound of exp(−rM(k))(A(r,k) − B(r,k)) over all real r. These conditions imply −log β(k)/M(k) → r⋆ + H(r⋆). Away from the crossing, unequal group rates make the faster term at most half the slower term. The dual and monotonicities give finite-threshold logarithmic bounds, then continuity squeezes their thresholds to r⋆. No rate for the cancelling difference at r⋆ is assumed.

## References

- Truth anchor: `D5/S3/Estimation/ErrorExponents/AttainedEnvelopeCrossing.H_strict_upper`
- Truth anchor: `D5/S3/Estimation/ErrorExponents/AttainedEnvelopeCrossing.bayes_exponent_limit`
- Truth anchor: `D5/S3/Estimation/ErrorExponents/AttainedEnvelopeCrossing.exists_optimizer`
- Truth anchor: `D5/S3/Estimation/ErrorExponents/AttainedEnvelopeCrossing.unique_crossing`
