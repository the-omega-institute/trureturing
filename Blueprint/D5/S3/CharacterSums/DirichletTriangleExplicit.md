# The centered Dirichlet triangular explicit formula

## Abstract

The centered Dirichlet triangular explicit formula

**Definition 1.1 (The centered zero kernel).**

$$\forall rho \in \mathbb{C} ,\; \forall x \in \mathbb{R} ,\; \operatorname{K} \left(rho, x\right) = \frac{x^{rho}}{rho \cdot \left(rho + 1\right)} - \frac{2}{rho \cdot \left(2 - rho\right)} + \frac{3}{x \cdot \left(rho + 1\right) \cdot \left(2 - rho\right)}$$

*Formalization.* `D5/S3/CharacterSums/DirichletTriangleExplicit.zeroKernel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The three terms are grouped before summation. Each denominator is nonzero at a zero of a primitive nonprincipal completion. At x=1 the grouped kernel vanishes. Powers use the complex principal power of the positive real x.

**Definition 1.2 (The actual zero divisor).**

$$\forall q \in \mathbb{N} ,\; \forall chi \in \operatorname{DirichletCharacter} \left(\mathbb{C} , q\right),\; \forall x \in \mathbb{R} ,\; \operatorname{Z} \left(chi, x\right) = \sum_{rho \in \operatorname{zeros} \left(chi\right)} {\operatorname{m} \left(chi, rho\right) \cdot \operatorname{K} \left(rho, x\right)}$$

*Formalization.* `D5/S3/CharacterSums/DirichletTriangleExplicit.zeroTriangle` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The index consists of distinct zeros of the actual modulus-normalized completion. The coefficient m is its analytic order. Thus multiplicity is counted exactly once. The three coefficient sums are absolutely convergent; no separate sum of reciprocal zeros is introduced.

**Theorem 1.3 (The exact explicit formula).**

$$\forall q \in \mathbb{N} ,\; 0 < q \Rightarrow \left(\forall chi \in \operatorname{DirichletCharacter} \left(\mathbb{C} , q\right),\; \operatorname{primitive} \left(chi\right) \Rightarrow \left(chi \ne 1 \Rightarrow \left(\forall x \in \mathbb{R} ,\; 1 \le x \Rightarrow \operatorname{S} \left(chi, x\right) = 0 - \operatorname{Z} \left(chi, x\right) - \left(1 - \frac{1}{x}\right) \cdot \operatorname{ell} \left(chi, 2\right) + \operatorname{C} \left(chi, x\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/CharacterSums/DirichletTriangleExplicit.characterTriangle_explicit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here S is characterTriangle, Z is zeroTriangle, ell is the actual logarithmic derivative of the Dirichlet L-function; C is parityCorrection. The zero terms are grouped at each zero. For even characters C is 1-log(x)+(log(2)-1)/x minus the full even trivial tail. For odd characters C is -1+(log(x)+2-log(2))/x minus x inverse times the existing full trivial tail. The conductor and Euler constants cancel after centering the completed logarithmic derivative at two.

The arithmetic Perron formula comes from DirichletTrianglePerron. The two-point difference formula supplies the three convergent zero coefficients. Absolute domination justifies the spectral Laplace exchange. The centered zero transform is (H(s)-H(2))/(s(s+1)); the parity correction has transform (psi((s+a)/2)-psi((2+a)/2))/(2s(s+1)). Their sum is the actual negative Dirichlet logarithmic derivative divided by s(s+1). Fourier inversion and the already proved Perron formula then recover S. The excluded Fourier frequency has measure zero. The endpoint x=1 follows from the exact trivial-tail masses. No RH assumption is used.

Primitivity supplies reflection and the zero strip of the completion. The nonprincipal assumption supplies entireness without a pole correction. The half-axis x>=1 is the convergence domain of the trivial tails, and the initial endpoint is included by its exact vanishing.

## References

- Truth anchor: `D5/S3/CharacterSums/DirichletTriangleExplicit.characterTriangle_explicit`
- Truth anchor: `D5/S3/CharacterSums/DirichletTriangleExplicit.zeroKernel`
- Truth anchor: `D5/S3/CharacterSums/DirichletTriangleExplicit.zeroTriangle`
- Dependency: [D5/S3/CharacterSums/DirichletCompletion](DirichletCompletion.md)
- Dependency: [D5/S3/CharacterSums/DirichletTriangleExplicitGamma](DirichletTriangleExplicitGamma.md)
- Dependency: [D5/S3/CharacterSums/DirichletTrianglePerron](DirichletTrianglePerron.md)
