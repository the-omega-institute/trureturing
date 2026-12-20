# Absolute readout distortion for one tail anchor

## Abstract

The strict positive-ordinate tail has a two-sided bound for absolute distortion to one mark.

**Theorem 1.1 (One-anchor bounds for the corrected reference measure).**

Lean statement: `D5/S3/Weil/ZetaTail/TailAnchorDistortion.referenceLaw_tail_anchor_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZetaTail/TailAnchorDistortion.referenceLaw_tail_anchor_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a real exponent s > 2 and a set S containing almost every ordinate for the corrected reference measure. Use the readout F(u) = u/(log u)ˢ on the strict tail (H,∞). Write W for its integral on that tail and E for 5(log H)^(1−s)/(π firstLiMass). For all sufficiently large H, every real mark r has integral of |F(u) − r| on the tail at least W − E. Some ordinate v in S ∩ (H,4H] gives mark F(v) and an integral at most W + E.

The strict mass expansion bounds the mass above 4H by half the mass above H. The readout is increasing there, so the part at or below F(4H) has at least half the tail mass. For marks above this threshold, the additional absolute deviation on that part offsets any reduction of the excess above the threshold. For marks at or below the threshold, the absolute deviation dominates that excess pointwise. Subtracting the threshold times the tail mass from W then gives the lower bound.

Positive mass in (H,4H] supplies an allowed ordinate v. Its nonnegative readout is bounded by F(4H), so the triangle inequality bounds its cost by W plus F(4H) times the tail mass. The same mass expansion bounds that product by E. These integrals use the original measure restricted to (H,∞), without normalizing the tail.

## References

- Truth anchor: `D5/S3/Weil/ZetaTail/TailAnchorDistortion.referenceLaw_tail_anchor_bounds`
- Dependency: [D5/S3/Weil/ZetaTail/PositiveOrdinateStrictMass](PositiveOrdinateStrictMass.md)
