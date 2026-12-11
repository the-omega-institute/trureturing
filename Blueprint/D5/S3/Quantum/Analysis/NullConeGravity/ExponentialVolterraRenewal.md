# Exponential Volterra renewal

## Abstract

A finite-interval Volterra resolvent gives exact cancellation of two radiation decay profiles.

**Theorem 1.1 (Exact renewal and transfer of three profiles).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/ExponentialVolterraRenewal.renewal_and_responses`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/ExponentialVolterraRenewal.renewal_and_responses` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write m(x)=3/8 (exp(−x/4)−exp(−3x/4)) and r(x)=3/16 (1−exp(−x)). The resolvent satisfies r(x)=m(x)+∫₀ˣ m(y)r(x−y)dy. The theorem uses oriented real interval integrals, so its identities hold for every real x. The causal application uses x≥0.

For hν(x)=exp(−νx), the response hν(x)+∫₀ˣ r(x−y)hν(y)dy has the exact coefficient 0, 0 or 8/7 on hν for ν=1/4, 3/4 or 7/4 respectively. The remaining terms are constant and proportional to exp(−x). The proof integrates the products exp(−ay)exp(−b(x−y)) by an explicit antiderivative for distinct rates.

The compatible radiation decay argument uses these identities after its logarithmic-time change of variables. Its bounds on the time-dependent kernels and its matching to the undifferentiated constraint are supplied by the written proof. [Compatible radiation decay experiment](https://github.com/the-omega-institute/trureturing-experiments/pull/3089)

## References

- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/ExponentialVolterraRenewal.renewal_and_responses`
