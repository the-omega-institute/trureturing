# The dyadic valuation of the odd Euler up-down numbers

## Abstract

The odd ordinary Euler up-down numbers have an exact dyadic valuation.

E denotes the ordinary Euler up-down sequence A000111 with E(0)=1. At index k=2n-1 it equals the tangent number T(n) of Brent and Harvey, Fast Computation of Bernoulli, Tangent and Secant Numbers, §2 and equation (14), arXiv:1108.0286v3.

**Theorem 1.1 (The exact valuation at every odd index).**

$$\forall k: \mathbb{N}, \operatorname{Odd}\left(k\right) \implies \left(v_{2}\right)\left(\operatorname{E}\left(k\right)\right) = k - \left(v_{2}\right)\left(k + 1\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/EulerTangentValuation.tangent_valuation_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Rescale the Bernoulli generating series at 2X and 4X and subtract. The coefficient at k+1 gives the signed tangent coefficient times k+1 as a product of the Bernoulli number of index k+1, a power of two, and an odd factor. The Bernoulli number has valuation minus one because k+1 is positive and even. The sign preserves the valuation, so the sum of the valuations of E(k) and k+1 equals k. At k=1 the valuation is zero.

## References

- Truth anchor: `D5/S1/Recurrence/Periodic/EulerTangentValuation.tangent_valuation_exact`
- Dependency: [D5/S1/Recurrence/Periodic/EulerTwoPrimary](EulerTwoPrimary.md)
