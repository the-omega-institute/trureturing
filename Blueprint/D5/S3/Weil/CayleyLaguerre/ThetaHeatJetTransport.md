# All-Order Transport for the Actual Theta Heat Source

## Abstract

The full theta heat transform and all its Fourier moments exist at every complex time and satisfy exact derivative recursions.

Phi is the literal even sourceThetaKernel and xiReading is the pole-free completed zeta function. All integrals use real Lebesgue measure on the full line. There is no probability normalization, half-line factor, or factor of two pi in the Fourier exponent.

**Definition 1.1 (One common source).**

$$\forall k\in \mathbb{N},t,z\in \mathbb{C}:M_{k}(t,z)=\int_{\mathbb{R}}x^{k}\phi(x)\exp(tx^{2}+izx)\,dx$$

*Formalization.* `D5/S3/Weil/CayleyLaguerre/ThetaHeatJetTransport.thetaHeatMoment` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The moment index k is a raw power of x. Consequently differentiation in the Fourier parameter contributes i, while differentiation in heat time raises k by two. Complex heat time gives an analytic extension of the usual real backward heat family.

**Theorem 1.2 (Integrability, all orders, and the initial value).**

$$(\forall k\in \mathbb{N},t,z\in \mathbb{C}:(x\mapsto x^{k}\phi(x)\exp(tx^{2}+izx))\in L^{1}(\mathbb{R})\land \operatorname{HasDerivAt}(w\mapsto M_{k}(w,z),M_{k+2}(t,z),t)\land \operatorname{HasDerivAt}(w\mapsto M_{k}(t,w),iM_{k+1}(t,z),z))\land (\forall z\in \mathbb{C}:M_{0}(0,z)=\operatorname{xiReading}(\frac{1}{2}+iz))\land (\forall t,z\in \mathbb{C}:\operatorname{deriv}(w\mapsto M_{0}(w,z),t)=-\operatorname{deriv}(\operatorname{deriv}(w\mapsto M_{0}(t,w)),z))$$

*Proof.* Machine-checked in Lean as `D5/S3/Weil/CayleyLaguerre/ThetaHeatJetTransport.actual_theta_heat_jet_transport` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real A the literal summand is bounded by b(n) exp(E(A)-A x^2), where b(n)=thetaMajorant(n) and E(A)=(A+1)^2/4+81/16. Summing uses the existing summability of b. The exponential series gives x^4 <= (pi/2) exp(2|x|); completing two squares absorbs A x^2+9|x|/2. Thus an arbitrary Gaussian decay rate is available, rather than a bound restricted to a finite interval of heat times.

For any real A,B and every natural k, the weighted function |x|^k exp(A x^2+B|x|) Phi(x) is integrable. Choose the preceding decay rate A+2 and use B|x| <= x^2+B^2/4. On a unit disk in either complex parameter, the derivative integrands are bounded by one such weighted moment. Dominated differentiation therefore gives both HasDerivAt statements at every order. Applying the Fourier derivative twice gives i^2=-1 and the backward heat equation. At time zero the existing full theta Fourier identity identifies the initial value with xiReading.

These are analytic transport identities for the actual source. They establish neither positivity of the full Weil form nor preservation of real zeros. In particular, they give no upper bound on the de Bruijn-Newman constant.

## References

- Truth anchor: `D5/S3/Weil/CayleyLaguerre/ThetaHeatJetTransport.actual_theta_heat_jet_transport`
- Truth anchor: `D5/S3/Weil/CayleyLaguerre/ThetaHeatJetTransport.thetaHeatMoment`
- Dependency: [D5/S3/Analytic/Fourier/XiThetaTransform](../../Analytic/Fourier/XiThetaTransform.md)
