# An endpoint-aware test for the minimum on a residual band

## Abstract

Weighted tails characterize every minimizing threshold on a closed residual band.

**Theorem 1.1 (Reciprocal-weighted tail conditions for a band minimum).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/StopLossBandCrossing.band_minimizer_iff_tail`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/StopLossBandCrossing.band_minimizer_iff_tail` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let Q be carried by [c,∞) with c positive and let g be Q-integrable. Fix a closed band [l,r] with c ≤ l on which g is nonnegative almost everywhere in the open interior. Define μ by weighting the restriction to (l,r) by g(w)/w. Define b to be the negative integral of g(w)/w on [r,∞), including any atom at r.

On [l,r], the residual is a constant plus the stop-loss function of μ and the linear term bt. A point q in the band minimizes the residual exactly when μ((q,∞)) ≤ b whenever q < r and b ≤ μ([q,∞)) whenever l < q. A missing direction at an endpoint waives that comparison.

For two ordered thresholds the decrease in the stop-loss function lies between the threshold distance times the closed tail at the right threshold and that distance times the open tail at the left threshold. These bounds prove sufficiency. Approaching q from each available side and taking the corresponding limit of tail masses proves necessity.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/StopLossBandCrossing.band_minimizer_iff_tail`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/InfiniteReciprocalSurvival](InfiniteReciprocalSurvival.md)
