# Independence at arbitrary positive real scales

## Abstract

The first active jump separates every finite relation among positive real Nyman scales.

The carrier is the existing complex L2 space on the positive half-line with Lebesgue measure. A scale is any strictly positive real number; no rationality or arithmetic condition on ratios is imposed. The fractional-part family extends the real-dilation Nyman family described by Baez-Duarte. The proof below uses its literal representative and does not invoke a density criterion.

**Definition 1.1 (The positive-scale source vector).**

$$\forall a\in \mathbb{R}_{>0}, rho_{a}=[x\mapsto \operatorname{fract}(\frac{1}{ax})]_{L^{2}}$$

*Formalization.* `D5/S3/Observer/Hilbert/NymanPositiveScaleIndependence.source` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The brackets denote the L2 equivalence class on the positive half-line. The squared absolute value of the representative is bounded by one on (0,1/a] and equals 1/(a*x)^2 on (1/a,infinity), so both pieces are integrable. At a at least one the definition uses the existing realSourceVector directly; it therefore preserves that source realization and its natural-parameter specialization.

**Theorem 1.2 (Linear independence of all positive scales).**

$$\operatorname{LinearIndependent}_{\mathbb{C}} (rho_{a})_{a\in \mathbb{R}_{>0}}$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Hilbert/NymanPositiveScaleIndependence.positive_scale_linearIndependent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Linear independence means that every finite complex relation has all coefficients zero. Suppose a relation vanishes as an L2 class and has a nonempty coefficient support. Let a0 be its least active scale and put S=sum c_a/a. On x>1/a0 the representative is S/x. A finite open tail interval has positive measure, so almost-everywhere vanishing forces S=0.

Take b to be the minimum of 2*a0 and all other active scales. Then a0<b<=2*a0. On the open interval (1/b,1/a0), only the a0 term has crossed its first integer quotient: the relation is S/x-c_a0. This interval also has positive measure, forcing c_a0=0 and contradicting its active status. Prescribed endpoint evaluations of L2 classes are never used; each interval supplies a point where the literal representative satisfies the almost-everywhere relation.

Strict positivity excludes the zero function at scale zero, and distinct indices in the positive-real subtype exclude duplicate scales. The theorem is qualitative: it supplies neither a uniform lower Gram eigenvalue nor the 75/pi^2 coercivity estimate, density, or an independent proof of RH.

## References

- Truth anchor: `D5/S3/Observer/Hilbert/NymanPositiveScaleIndependence.positive_scale_linearIndependent`
- Truth anchor: `D5/S3/Observer/Hilbert/NymanPositiveScaleIndependence.source`
- Dependency: [D5/S3/Observer/Hilbert/NymanHalflineMellinKernel](NymanHalflineMellinKernel.md)
