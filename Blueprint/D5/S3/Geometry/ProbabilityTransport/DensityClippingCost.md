# Transport clipping with a common reference measure

## Abstract

Pairwise clipping cost is controlled by the difference of the two densities.

**Theorem 1.1 (An upper bound for the cost lost by clipping).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/DensityClippingCost.coupling_clipping_density_difference`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/DensityClippingCost.coupling_clipping_density_difference` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Gabriel Peyré and Marco Cuturi (2019). *Computational Optimal Transport with Applications to Data Sciences*. DOI: [10.1561/2200000073](https://doi.org/10.1561/2200000073). URL: <https://arxiv.org/abs/1803.00567v4>.

*Commentary.*

Let P be a real probability measure with finite first absolute moment. Let p and q be measurable nonnegative densities with a common almost-everywhere finite bound and probability laws μ and ν relative to P. Clip both laws by sending x to min(x,R) for a real threshold R. The absolute-distance coupling cost of μ and ν is at most the clipped coupling cost plus the integral of |p−q| times max(x−R,0) against P.

Write T(x) = min(x,R) and let Δf be the difference of the two expectations of a 1-Lipschitz function f. The original Δf minus the clipped Δf equals the integral of (p−q)(f−f∘T) against P. The inequalities |f(x)| ≤ |x| + |f(0)| and |f(T(x))| ≤ |x| + |R| + |f(0)| give integrability using the density bound and the finite first moment. Since |f(x)−f(T(x))| ≤ max(x−R,0), the signed integral is bounded by the stated penalty. Every coupling bounds the clipped Δf. The repository's coupling-to-dual estimate bounds the original cost by the supremum of Δf.

At R = 0, use the equal mixture of point masses at 0 and 1 for P and take the two laws to be the individual point masses. The original cost and the penalty both equal one, and the clipped cost is zero. Thus one is the smallest universal coefficient of the penalty.

Proposition 2.5 in the cited source gives the Kantorovich dual. Equation (6.1) gives the 1-Lipschitz test formulation for the absolute-distance cost.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/DensityClippingCost.coupling_clipping_density_difference`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/CostCoupling](CostCoupling.md)
