# The least common calibration error is determined by pairs

## Abstract

Which tolerance allows one scalar calibration to fit every observation in a family?

Take a nonempty family of real reference centers cᵢ with positive tolerance weights wᵢ. At a proposed tolerance M an observation admits the offsets k with |k−cᵢ|≤Mwᵢ. Write Fit(M) for existence of one offset admitted by every observation. Let G be the set of all |cᵢ−cⱼ|/(wᵢ+wⱼ), using all ordered pairs including equal indices. Assume G is bounded above, and let S be its supremum. The family can be infinite and its weights can approach zero. Distinct observations can share a center.

**Theorem 1.1 (A sharp threshold attained by a common scalar calibration).**

$$Fit(M) \Leftrightarrow S\le M$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/WeightedScalarCalibration.common_tolerance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an existing fit, the triangle inequality through k bounds each pairwise gap by M(wᵢ+wⱼ), so S≤M. Conversely every lower endpoint cᵢ−Mwᵢ is bounded above by every upper endpoint cⱼ+Mwⱼ. One upper endpoint bounds the whole nonempty set of lower endpoints. Their supremum lies in every closed interval. Taking M=S proves attainability even when no pair realizes its supremum. For example, with centers cₙ=1−1/(n+1) for n≥0 and weights one, S=1/2 and k=1/2 fits. Every finite pair gives a strictly smaller gap.

An affine error bᵢ−vᵢk with vᵢ nonzero gives cᵢ=bᵢ/vᵢ and wᵢ=1/|vᵢ|. In the continuum comparison of two sign readouts, the frozen repository declaration riemannHypothesis : RiemannHypothesis in D5.S3.Zeros.GRH supplies the critical-line phase exp(i Im(ρ) log p) for a prime p. Use the uniform height window [1000−r,1000+r] for the continuous reference preparation and independent signs conditional on height. One rotation is shared by the two pairs (5,11) and (5,13), while the target adds π/2000 to the second log frequency. At second order in r, each of the two second-sign means and two product means gives an affine error in the angular correction k. The normalized slopes are nonzero. The two marginal rows give the greatest pairwise gap, and half this gap is the limiting coefficient for the larger of the two total variations. The Taylor expansion and the experimental coefficients are calculated in the linked source. https://github.com/the-omega-institute/trureturing/issues/38334#issuecomment-7343921426

## References

- Truth anchor: `D5/S3/Observer/Conditioning/WeightedScalarCalibration.common_tolerance`
