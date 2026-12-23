# Growth in the second Mittag-Leffler parameter

## Abstract

For every fixed complex argument, the Mittag-Leffler function with first parameter two is entire in its second parameter and has order one and infinite exponential type.

**Definition 1.1 (The parameter series).**

$$\forall z: \mathbb{C}, \forall b: \mathbb{C}, \operatorname{F}\left(z, b\right) = \sum_{n=0}^{\infty} \frac{z^{n}}{\Gamma(b + 2n)}$$

*Formalization.* `D5/S3/Analytic/Asymptotics/MittagLefflerParameterGrowth.value` (`✓ std3`).

*Citation.* Shashank Chorge, Atul Dixit, and Gaurav Kumar (2026). *An inversion formula for the Lambert series of log^k(n), a mean-value theorem, and the Mittag-Leffler function E_{2,b}(z)*. URL: <https://arxiv.org/abs/2612.05967v1>.

*Commentary.*

This is equation (1.21) at first parameter two, extended to the whole b-plane using the entire reciprocal Gamma function. The reciprocal takes value zero at each nonpositive integer. The argument z is fixed and may be any complex number.

**Definition 1.2 (The disk supremum).**

$$\forall z: \mathbb{C}, \forall r: \mathbb{R}, \operatorname{M}\left(z, r\right) = \operatorname{sup}_{b\in\mathbb{C}\mid\left\lVert b \right\rVert \le r} \left\lVert \operatorname{F}\left(z, b\right) \right\rVert$$

*Formalization.* `D5/S3/Analytic/Asymptotics/MittagLefflerParameterGrowth.maximum` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Shashank Chorge, Atul Dixit, and Gaurav Kumar (2026). *An inversion formula for the Lambert series of log^k(n), a mean-value theorem, and the Mittag-Leffler function E_{2,b}(z)*. URL: <https://arxiv.org/abs/2612.05967v1>.

*Commentary.*

The supremum ranges over the complex closed disk of real radius r centered at zero. For nonnegative r the disk is nonempty and compact. The theorem proves attainment.

**Definition 1.3 (The clamped maximum).**

$$\forall z: \mathbb{C}, \forall r: \mathbb{R}, \operatorname{P}\left(z, r\right) = \operatorname{max}\left(e, \operatorname{M}\left(z, r\right)\right)$$

*Formalization.* `D5/S3/Analytic/Asymptotics/MittagLefflerParameterGrowth.positiveMaximum` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Shashank Chorge, Atul Dixit, and Gaurav Kumar (2026). *An inversion formula for the Lambert series of log^k(n), a mean-value theorem, and the Mittag-Leffler function E_{2,b}(z)*. URL: <https://arxiv.org/abs/2612.05967v1>.

*Commentary.*

The lower clamp e makes the double logarithm defined for the growth quotient. The clamp has no effect for sufficiently large r.

**Theorem 1.4 (Entireness, order one and infinite type).**

$$\forall z: \mathbb{C}, \operatorname{Differentiable}\left(\mathbb{C}, (b \mapsto \operatorname{F}\left(z, b\right))\right) \land (\forall r: \mathbb{R}, 0 \le r \implies \exists b: \mathbb{C}, \left\lVert b \right\rVert \le r \land \left\lVert \operatorname{F}\left(z, b\right) \right\rVert = \operatorname{M}\left(z, r\right)) \land \lim_{r\to+\infty} \frac{\operatorname{log}\left(\operatorname{log}\left(\operatorname{P}\left(z, r\right)\right)\right)}{\operatorname{log}\left(r\right)} = 1 \land \lim_{r\to+\infty} \frac{\operatorname{log}\left(\operatorname{M}\left(z, r\right)\right)}{r} = +\infty$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/MittagLefflerParameterGrowth.result` (`✓ std3`). ∎

*Resolves.* `Problems/chorge-dixit-kumar-2026-mittag-leffler-parameter-order` (proved) by `D5/S3/Analytic/Asymptotics/MittagLefflerParameterGrowth.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"chorge-dixit-kumar-2026-mittag-leffler-parameter-order","declaration_gid":"D5/S3/Analytic/Asymptotics/MittagLefflerParameterGrowth.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Shashank Chorge, Atul Dixit, and Gaurav Kumar (2026). *An inversion formula for the Lambert series of log^k(n), a mean-value theorem, and the Mittag-Leffler function E_{2,b}(z)*. URL: <https://arxiv.org/abs/2612.05967v1>.

*Commentary.*

For each fixed z, differentiability over the complex numbers holds throughout the b-plane. The disk maximum exists for every nonnegative radius. The order is defined by the limsup of the clamped double-log quotient as r tends to positive infinity. The quotient converges to one. The order-one type is the limsup of log M(z,r) divided by r. That quotient diverges to positive infinity.

Write g for reciprocal Gamma. On the strip 1 ≤ Re w ≤ 2, the fixed-strip bound gives C(1+|Im w|)^K exp(π|Im w|/2). The recurrence g(w)=w g(w+1) extends this bound to disks of radius R≥2 with the factor (2R+2)^(R+2). Shifting left from Re w≥1 introduces divisors with modulus at least one. Shifting right from Re w<1 introduces at most R+2 factors, each of modulus at most 2R+2.

Choose an integer L≥max(1,2|z|) and set J=ceil(r)+L and R=r+2J. For |b|≤r and n≥J, two Gamma steps make each successive term at most half the preceding term in norm. The terms through index J are bounded by max(1,|z|)^J times the reciprocal Gamma disk bound. The geometric tail gives local uniform convergence of the entire summands and bounds the disk maximum by (J+2) times this term bound. Its logarithm is O(r log r) for fixed z.

Absolute convergence gives F(z,b)−zF(z,b+2)=g(b). For each integer m≥1, take b=1/2−2m. Then reciprocal Gamma has modulus at least |g(1/2)| m^m/2 by iterating the recurrence. Both b and b+2 lie in the disk of radius 2m. The shift identity therefore gives M(z,2m)≥|g(1/2)| m^m/(2(1+|z|)). Taking m=floor(r/2) yields a positive multiple of r log r as an eventual lower bound for log M(z,r). The bounds squeeze the order quotient and force the type quotient to tend to infinity. The estimates also apply at z=0.

## References

- Truth anchor: `D5/S3/Analytic/Asymptotics/MittagLefflerParameterGrowth.maximum`
- Truth anchor: `D5/S3/Analytic/Asymptotics/MittagLefflerParameterGrowth.positiveMaximum`
- Truth anchor: `D5/S3/Analytic/Asymptotics/MittagLefflerParameterGrowth.result`
- Truth anchor: `D5/S3/Analytic/Asymptotics/MittagLefflerParameterGrowth.value`
- Dependency: [D5/S3/Analytic/Asymptotics/GammaVerticalReciprocalBounds](GammaVerticalReciprocalBounds.md)
