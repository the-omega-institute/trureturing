# Nyman Tail Centering

## Abstract

Exact tail energy and stable centering for finite Nyman approximants.

Use complex L2 with Lebesgue measure. On the positive half-line, chi is the indicator of (0,1) and rho_n(x) is fract(1/(n x)), for n at least one. On (0,1), r_n is the restriction of rho_n and the target is the constant one. The half-line and unit-interval norms below refer to these two distinct Hilbert spaces.

For every natural N, coefficients are indexed by n from one through N; equivalently n=i+1 for i in Fin N. Define S_N(c) as the sum of c_n rho_n and U_N(c) as the sum of c_n r_n. The empty sums are allowed. Define the tail coefficient and the corrected unit-interval approximant by

$\forall N\in \mathbb{N}, \forall c\in \mathbb{C}^{\operatorname{Fin}(N)}, a_{N}(c)=\sum_{n=1}^{N}\frac{c_{n}}{n}, g_{N}(c)=U_{N}(c)-a_{N}(c)r_{1}$

B_0 is the existing constrained Nyman class: finite sums of u_j fract(theta_j/x), where each real theta_j lies in (0,1] and the complex weighted coefficient sum of u_j theta_j is zero. Repeated parameters are permitted. Its closure and infimum distance use the unit-interval Hilbert norm. The number d_N is the distance from chi to the span of rho_1 through rho_N in the original positive-half-line Hilbert space.

The reciprocal-tail formula is classical: Baez-Duarte, Arithmetical Aspects of Beurling's Real Variable Reformulation of the Riemann Hypothesis, Section 1.2, writes the tail of a finite fractional-part sum as the weighted coefficient sum divided by x. The same section records Vasyunin's correction at parameter one for Mobius coefficients. The results below implement the same mechanism for arbitrary complex coefficients in the two L2 quotient spaces and derive the stated quantitative finite-distance comparison; no new literature theorem or optimal constant is claimed.

**Theorem 1.1 (The exact reciprocal-tail penalty).**

$$\forall N\in \mathbb{N}, \forall c\in \mathbb{C}^{\operatorname{Fin}(N)}, \Vert \mathrm{chi}-S_{N}(c)\Vert^{2}=\Vert 1-U_{N}(c)\Vert^{2}+\Vert a_{N}(c)\Vert^{2}$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Hilbert/NymanTailCentering.finite_error_split` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Luis Báez-Duarte (2000). *Arithmetical Aspects of Beurling's Real Variable Reformulation of the Riemann Hypothesis*. URL: <https://arxiv.org/abs/math/0011254v1>.

*Commentary.*

For x greater than one, rho_n(x)=1/(n x), so the synthesis has tail a_N(c)/x. The integral of x to the power minus two on (1,infinity) is exactly one. Splitting the squared error at one gives the identity; the endpoint singleton has Lebesgue measure zero. No coefficient constraint is assumed.

**Theorem 1.2 (Explicit constrained approximation).**

$$\forall N\in \mathbb{N}, \forall c\in \mathbb{C}^{\operatorname{Fin}(N)}, g_{N}(c)\in B_{0}\land \Vert 1-g_{N}(c)\Vert^{2}\le(1+\Vert r_{1}\Vert^{2})\Vert \mathrm{chi}-S_{N}(c)\Vert^{2}$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Hilbert/NymanTailCentering.centered_approximation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Luis Báez-Duarte (2000). *Arithmetical Aspects of Beurling's Real Variable Reformulation of the Riemann Hypothesis*. URL: <https://arxiv.org/abs/math/0011254v1>.

*Commentary.*

Prepend coefficient minus a_N(c) at parameter one to the original unit-interval synthesis. The new weighted sum is exactly zero. The corrected error is the local error plus a_N(c) r_1. The triangle inequality and the nonnegative square of the difference between the local error norm times the norm of r_1 and the absolute tail coefficient give the stated bound. The factor is not asserted to be optimal on the arithmetic shells.

**Theorem 1.3 (Comparison with the finite Gram distance).**

$$\forall N\in \mathbb{N}, \operatorname{infDist}(1,\overline{B_{0}})^{2}\le(1+\Vert r_{1}\Vert^{2})d_{N}^{2}$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Hilbert/NymanTailCentering.constrained_distance_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Luis Báez-Duarte (2000). *Arithmetical Aspects of Beurling's Real Variable Reformulation of the Riemann Hypothesis*. URL: <https://arxiv.org/abs/math/0011254v1>.

*Commentary.*

The finite half-line span has an orthogonal projection of chi. Choose coefficients for that projection and apply the explicit centering estimate. Its corrected vector belongs to B_0 and hence to its closure, so the infimum distance is bounded by its error. The statement includes N=0 and assumes neither RH nor convergence of the finite distances.

This comparison preserves the reciprocal tail when passing from half-line arithmetic approximation to the constrained unit-interval formulation. It supplies no new asymptotic approximation rate and does not construct the Volterra isometry used in the Burnol transformation.

## References

- Truth anchor: `D5/S3/Observer/Hilbert/NymanTailCentering.centered_approximation`
- Truth anchor: `D5/S3/Observer/Hilbert/NymanTailCentering.constrained_distance_le`
- Truth anchor: `D5/S3/Observer/Hilbert/NymanTailCentering.finite_error_split`
- Dependency: [D5/S3/Observer/Hilbert/NymanHalflineMellinKernel](NymanHalflineMellinKernel.md)
- Dependency: [D5/S3/Observer/Hilbert/NymanUnitIntervalMellin](NymanUnitIntervalMellin.md)
