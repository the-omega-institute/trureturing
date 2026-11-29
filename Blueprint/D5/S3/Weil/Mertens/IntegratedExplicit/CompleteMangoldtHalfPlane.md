# Absolute convergence in the open right half-plane

## Abstract

The Mellin transform of the complete Mangoldt remainder

**Theorem 1.1 (Absolute integrability of the first exponential moment).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/CompleteMangoldtHalfPlane.first_moment_integrable`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Mertens/IntegratedExplicit/CompleteMangoldtHalfPlane.first_moment_integrable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every complex s with Re(s)>1, the function y exp((1-s)y) is absolutely integrable over the positive real half-axis. Its norm is y exp(-(Re(s)-1)y), with a strictly positive decay rate.

**Theorem 1.2 (The exact first exponential moment).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/CompleteMangoldtHalfPlane.first_moment`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Mertens/IntegratedExplicit/CompleteMangoldtHalfPlane.first_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For Re(s)>1 the integral of y exp((1-s)y) over y>0 is 1/(s-1)^2. The primitive is exp((1-s)y)(y/(1-s)-1/(1-s)^2); its upper endpoint tends to zero by exponential decay. This supplies the logarithmic correction here and the first moment of the Dirichlet parity correction after replacing s by s+1.

**Theorem 1.3 (Transform of the inclusive integrated prime sum).**

$$\forall s \in \mathbb{C},\; 1 < \operatorname{Re}\left(s\right) \Rightarrow \left(\operatorname{IntegrableOn}\left((\lambda y \mapsto \operatorname{exp}\left(-\left(s \cdot y\right)\right) \cdot \operatorname{U}\left(\operatorname{exp}\left(y\right)\right)), \operatorname{Ioi}\left(0\right)\right) \land \int_{0}^{\infty} \operatorname{exp}\left(-\left(s \cdot y\right)\right) \cdot \operatorname{U}\left(\operatorname{exp}\left(y\right)\right) dy = \frac{\frac{-\zeta'\left(s\right)}{\zeta\left(s\right)}}{s \cdot \left(s - 1\right)} - \frac{1}{(s - 1)^{2}} + \frac{1 + \gamma}{s - 1}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Mertens/IntegratedExplicit/CompleteMangoldtHalfPlane.u_laplace_half_plane` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write x = exp(y). The measure x⁻¹ dx becomes dy, so the Mellin transform of U on x > 1 is the Laplace transform of U(exp(y)) on y > 0. Re(s)>1 makes the arithmetic series absolutely convergent.

Fix σ = Re(s). Each nonnegative Mangoldt ramp is multiplied by exp(−sy). Its norm equals the ramp multiplied by exp(−σy). Its norm integral thus equals the real part of the individual ramp transform at σ. The convergent von Mangoldt Dirichlet series at σ makes these norm integrals summable. Tonelli gives absolute integrability of the sum, and its complex integral can be computed term by term, yielding (−ζ′(s)/ζ(s))/(s(s−1)).

The logarithmic correction integrates to −1/(s−1)² and the linear correction integrates to (1+γ)/(s−1). In the first moment the boundary term at infinity vanishes because y exp(−(σ−1)y) tends to zero.

## References

- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/CompleteMangoldtHalfPlane.first_moment`
- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/CompleteMangoldtHalfPlane.first_moment_integrable`
- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/CompleteMangoldtHalfPlane.u_laplace_half_plane`
- Dependency: [D5/S3/Weil/Mertens/IntegratedExplicit/CompleteMangoldtLaplace](CompleteMangoldtLaplace.md)
