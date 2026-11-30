# Exact midpoint response of a normalized ramp

## Abstract

A weighted midpoint excess has an exact local response for each ramp.

**Theorem 1.1 (Exact weighted midpoint excess).**

$$\forall p \in \mathbb{R},\; \forall q \in \mathbb{R},\; \forall x \in \mathbb{R},\; \forall y \in \mathbb{R},\; \left(0 \le q \land \left(q \le p \land 0 \le y\right)\right) \Rightarrow \operatorname{max}\left(p \cdot x - q \cdot y, 0\right) + \operatorname{max}\left(q \cdot x - p \cdot y, 0\right) - (p + q) \cdot \operatorname{max}\left(x - y, 0\right) = \operatorname{max}\left(\operatorname{min}\left(p \cdot x - q \cdot y, p \cdot y - q \cdot x\right), 0\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Mertens/IntegratedExplicit/RHMangoldtRampTent.ramp_midpoint_excess_eq_max_min` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The right-hand side is the source readout rampTent(p,q,y,x). Split at x = y, and on the upper side also split at qx = py. The signs select the appropriate branches of the two maxima and the minimum.

For p = 2, q = 1 and y = 1, the value is zero at x = 1/2 and x = 2 and is one at x = 1.

For a positive integer n, the normalized ramp in MangoldtCriticalGap, using the weight from CompleteMangoldtLaplace, has the form Λ(n) max(exp(t/2)/n − exp(−t/2), 0). Here Λ is the von Mangoldt function. Take p = exp(|h|/2), q = exp(−|h|/2), x = exp(t/2)/n and y = exp(−t/2). After multiplication by Λ(n), the identity gives the contribution of n to the weighted midpoint excess. The two affine terms in the minimum are positive exactly when exp(t−|h|) < n < exp(t+|h|). The weighted contribution is positive precisely for prime powers in this open interval and vanishes at either endpoint. For h = 0 the interval is empty and every contribution vanishes.

## References

- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/RHMangoldtRampTent.ramp_midpoint_excess_eq_max_min`
