# Exact midpoint response of a normalized ramp

## Abstract

A weighted midpoint excess has an exact local response for each ramp.

**Theorem 1.1 (Exact weighted midpoint excess).**

$$\forall p \in \mathbb{R},\; \forall q \in \mathbb{R},\; \forall x \in \mathbb{R},\; \forall y \in \mathbb{R},\; \left(0 \le q \land \left(q \le p \land 0 \le y\right)\right) \Rightarrow \operatorname{max}\left(p \cdot x - q \cdot y, 0\right) + \operatorname{max}\left(q \cdot x - p \cdot y, 0\right) - (p + q) \cdot \operatorname{max}\left(x - y, 0\right) = \operatorname{max}\left(\operatorname{min}\left(p \cdot x - q \cdot y, p \cdot y - q \cdot x\right), 0\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/RHMangoldtRampTent.ramp_midpoint_excess_eq_max_min` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The right-hand side is the source readout rampTent(p,q,y,x). Split at x = y, and on the upper side also split at qx = py. The signs select the appropriate branches of the two maxima and the minimum.

For p = 2, q = 1 and y = 1, the value is zero at x = 1/2 and x = 2 and is one at x = 1. The identity therefore records an aperture boundary exactly. The result is a real algebra identity. The normalized Mangoldt ramp gives an application by specialization.

## References

- Truth anchor: `D5/S3/Analytic/RHMangoldtRampTent.ramp_midpoint_excess_eq_max_min`
