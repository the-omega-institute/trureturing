# Heat-difference moments

## Abstract

A lower bound for limiting weighted energy from two heat differences.

**Definition 1.1 (Heat-difference quotient).**

Lean statement: `D5/S3/Analytic/Fourier/HeatDifferenceMoments.heatWeight`

*Formalization.* `D5/S3/Analytic/Fourier/HeatDifferenceMoments.heatWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a nonnegative real weight a and real parameter γ, the heat weight is the extended nonnegative real value of (1 − exp(−γa))/γ. For γ > 0 the quotient is nonnegative.

**Definition 1.2 (Weighted squared norm).**

Lean statement: `D5/S3/Analytic/Fourier/HeatDifferenceMoments.weightedMoment`

*Formalization.* `D5/S3/Analytic/Fourier/HeatDifferenceMoments.weightedMoment` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a measure μ on the real line, an extended nonnegative weight w and a complex L² profile f, the moment is the extended integral of w(x)|f(x)|² against μ, using the L² representative.

**Theorem 1.3 (Lower bound for the sums of heat-difference moments).**

Lean statement: `D5/S3/Analytic/Fourier/HeatDifferenceMoments.weightedMoment_add_le_liminf`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/HeatDifferenceMoments.weightedMoment_add_le_liminf` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let μ be a measure on the real line, let a and b be nonnegative real weights measurable almost everywhere for μ, and let f, g and all gₙ belong to complex L²(μ). Suppose gₙ converges strongly to g and γₙ is a sequence of positive real numbers tending to zero. The sum of the a-moment of f and the b-moment of g is at most the lower limit of the sums of the heat-weighted a-moment of f and the heat-weighted b-moment of gₙ, both evaluated at γₙ.

Choose indices on which the sum approaches its lower limit, then extract a further subsequence along which the varying L² profile converges almost everywhere. The derivative of the exponential at zero gives the corresponding pointwise limits of both heat weights. Fatou's lemma applied to the sum of the two nonnegative integrands yields the bound.

For Lebesgue measure, take a(ρ) = max(ρ, 0) and b(u) = u². An eventual upper bound B on the sum of the heat-difference integrals bounds their lower limit, so the same B bounds the sum of both limiting moments. This is the limiting weighted-energy step in the Dirichlet-trace argument. https://github.com/the-omega-institute/trureturing/issues/42110

## References

- Truth anchor: `D5/S3/Analytic/Fourier/HeatDifferenceMoments.heatWeight`
- Truth anchor: `D5/S3/Analytic/Fourier/HeatDifferenceMoments.weightedMoment`
- Truth anchor: `D5/S3/Analytic/Fourier/HeatDifferenceMoments.weightedMoment_add_le_liminf`
