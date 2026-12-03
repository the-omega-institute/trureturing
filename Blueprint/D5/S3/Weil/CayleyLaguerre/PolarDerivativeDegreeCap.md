# Degree Caps and Polar Derivatives

## Abstract

A real degree cap controls polar differentiation in a closed half-plane.

**Theorem 1.1 (Half-plane preservation with a real degree cap).**

$$\forall P\in \mathbb{C}[X], \forall a\in \mathbb{C}, \forall D\in \mathbb{R}, 0 < D \land \operatorname{Im}(a) < 0 \land \operatorname{natDegree}(P) \le D \land \operatorname{U}(P) \Rightarrow \operatorname{U}(\operatorname{E}(P, a, D))$$

*Proof.* Machine-checked in Lean as `D5/S3/Weil/CayleyLaguerre/PolarDerivativeDegreeCap.polar_derivative_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write U(P) for the assertion that every complex evaluation zero of P has nonnegative imaginary part, and E(P,a,D)=DP-(X-a)P'. The cap D is any positive real number at least the natural degree of P. The pole a is strictly below the real axis. Neither simple zeros nor exact degree are required, and nonzero constants are included. U excludes the zero polynomial.

At a point z below the axis, P(z) is nonzero. List its n roots with multiplicity and set u(j)=1/(z-r(j)), S=sum u(j), Q=sum abs(u(j)) squared, and M=abs(S) squared. Logarithmic differentiation gives S=P'(z)/P(z). With y=Im(z), the root enclosure gives Im(S) at least -yQ. The triangle inequality and Cauchy-Schwarz give M at most nQ, hence at most DQ. A zero of E would imply (z-a)S=D and M positive. Multiplying by conjugate(S) and taking imaginary parts gives (y-Im(a))M=-D Im(S), at most DyQ, at most yM. This contradicts Im(a) negative. No division by z-a occurs.

For D=n this is the closed half-plane case of Laguerre's theorem. See Abdul Aziz, A new proof of Laguerre's theorem about the zeros of polynomials, Bulletin of the Australian Mathematical Society 33, pages 131-138, Theorem A and the half-plane proof on page 136, https://doi.org/10.1017/S0004972700002951. The argument above also covers real caps greater than n. This is a finite polynomial theorem; it supplies no initial zero enclosure for the theta heat source.

**Theorem 1.2 (An exact criterion using the true derivative).**

$$\forall p\in \mathbb{R}[X], \forall D\in \mathbb{R}, \operatorname{natDegree}(p) \le D \Rightarrow (\operatorname{H}(p) \iff \operatorname{U}(\operatorname{pc}(p) - (X + i)\operatorname{pc}(\operatorname{derivative}(p)/D)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Weil/CayleyLaguerre/PolarDerivativeDegreeCap.hyperbolic_iff_normalized_polar_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a real polynomial p, pc denotes coefficientwise complexification, and H(p) means that every complex evaluation zero of pc(p) is real. For D at least the natural degree, take the real companion q=p'/D, with inverse zero at D=0. At D=0 the degree bound forces p to be constant and the polar expression is pc(p). For D positive, applying preservation to pc(p) at a=-i proves that H(p) implies U(pc(p)-(X+i)pc(q)). The reverse direction is the polar companion reflection theorem and needs no degree assumption. Thus the normalized genuine derivative gives an equivalence, retaining repeated roots and polynomials of degree smaller than D. The evaluation-zero definition makes both sides false for p=0.

## References

- Truth anchor: `D5/S3/Weil/CayleyLaguerre/PolarDerivativeDegreeCap.hyperbolic_iff_normalized_polar_upper`
- Truth anchor: `D5/S3/Weil/CayleyLaguerre/PolarDerivativeDegreeCap.polar_derivative_upper`
- Dependency: [D5/S3/Weil/CayleyLaguerre/PolarDerivativeHalfPlane](PolarDerivativeHalfPlane.md)
