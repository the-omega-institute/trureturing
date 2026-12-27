# Two probes on the rational projective line

## Abstract

When squared overlaps with two rational probes determine every rational ray.

A ray is a pair of integers, not both zero, up to proportionality. The squared overlap of (p, q) and (r, s) is overlap(p, q, r, s) = (pr + qs) squared / ((p squared + q squared)(r squared + s squared)). Written nonzero(p, q), the pair (p, q) differs from (0, 0). Written sameRay(a, b, c, d), both pairs are nonzero and ad = cb. A fraction with denominator zero has the value undefined, which is equivalent only to itself. Equality between fractions is equality of rational numbers by cross multiplication.

The mathematics belongs to OmegaMath, and the theorem below applies its proof.

**Theorem 1.1 (Two probes that determine every ray).**

$$\forall p, q, r, s, \left(\operatorname{nonzero}\left(p, q\right) \land \operatorname{nonzero}\left(r, s\right)\right) \Rightarrow \left((\forall a, b, c, d, \left(\left(\left(\operatorname{nonzero}\left(a, b\right) \land \operatorname{nonzero}\left(c, d\right)\right) \land \operatorname{overlap}\left(a, b, p, q\right) = \operatorname{overlap}\left(c, d, p, q\right)\right) \land \operatorname{overlap}\left(a, b, r, s\right) = \operatorname{overlap}\left(c, d, r, s\right)\right) \Rightarrow \operatorname{sameRay}\left(a, b, c, d\right)) \Leftrightarrow \left(p \cdot s - q \cdot r \ne 0 \land p \cdot r + q \cdot s \ne 0\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/ProjectiveCircle/TwoProbeOverlap.two_probe_injective_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Cayley point of a pair (p, q) is (X, Y) with X = (q squared - p squared) / (p squared + q squared) and Y = 2pq / (p squared + q squared), and two pairs have the same Cayley point exactly when they lie on the same ray. Twice an overlap minus one is the dot product of the two Cayley points, so the two readings are linear equations for the Cayley point of the ray. After clearing denominators their determinant is -2(ps - qr)(pr + qs), so they have at most one solution exactly when the probes are neither parallel nor perpendicular.

This is Omega.Projective.Circle.twoProbeOverlap_injective_iff.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/ProjectiveCircle/TwoProbeOverlap.two_probe_injective_iff`
