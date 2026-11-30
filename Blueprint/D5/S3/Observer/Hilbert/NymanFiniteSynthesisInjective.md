# Nondegeneracy of finite Nyman synthesis

## Abstract

Integer reciprocal cells determine all coefficients in a finite Nyman synthesis.

Let f_n be the complex L2 class of x |-> fract(1/(n*x)) on the positive half-line with Lebesgue measure. For N natural, V_N is the finite synthesis with columns f_1 through f_N. The coefficient space is C^N with its usual Hermitian inner product.

**Theorem 1.1 (The quotient on an integer reciprocal cell).**

$$\forall n,m\in \mathbb{N}, \forall x\in \mathbb{R}, m\le\frac{1}{x}<m+1\Rightarrow \operatorname{fract}(\frac{1}{nx})=\frac{1}{nx}-\operatorname{div}_{N}(m,n)$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Hilbert/NymanFiniteSynthesisInjective.fractional_on_integer_cell` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The symbol div_N denotes natural-number division. The reciprocal-cell condition fixes floor(1/x)=m, and division of a real argument by a natural number commutes with taking its integer floor. Consequently the subtracted integer is the natural quotient m/n. Division by zero is zero; no positivity hypothesis on n or x is needed. The same identity determines the representative of every finite synthesis on the cell.

**Theorem 1.2 (Recovery of finite coefficients).**

$$\forall N\in \mathbb{N}, \forall c,d\in \mathbb{C}^{N}, V_{N}c = V_{N}d \Rightarrow c = d$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Hilbert/NymanFiniteSynthesisInjective.synthesis_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a vanishing synthesis, put A = sum c_i/(i+1) and B_m = sum c_i floor(m/(i+1)). On the interval (1/(m+1), 1/(m+1/2)), the literal representative equals A/x - B_m. Each interval has positive measure, so it contains a point where this representative is zero. The cell m=0 gives A=0, and all cells then give B_m=0. Inductively, after c_0 through c_(k-1) vanish, B_(k+1)=c_k: the higher-index integer quotients vanish. This recovers every coefficient without evaluating an arbitrary L2 class at a point.

The statement includes N=0 and assumes no Riemann hypothesis. Quantitative lower spectral bounds and limiting density require further estimates and are not asserted here.

## References

- Truth anchor: `D5/S3/Observer/Hilbert/NymanFiniteSynthesisInjective.fractional_on_integer_cell`
- Truth anchor: `D5/S3/Observer/Hilbert/NymanFiniteSynthesisInjective.synthesis_injective`
- Dependency: [D5/S3/Observer/Hilbert/NymanTailCentering](NymanTailCentering.md)
