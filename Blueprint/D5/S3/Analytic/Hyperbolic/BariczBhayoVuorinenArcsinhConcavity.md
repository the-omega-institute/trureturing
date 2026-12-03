# Generalized arcsinh fails parameter concavity near zero

## Abstract

A rational midpoint comparison disproves ordinary parameter concavity of generalized arcsinh.

**Definition 1.1 (The generalized inverse hyperbolic sine).**

$$\operatorname{arcsinh}\left(p, x\right) = \int_{0}^{x} (1+t^{p})^{\frac{-1}{p}}\,dt$$

*Formalization.* `D5/S3/Analytic/Hyperbolic/BariczBhayoVuorinenArcsinhConcavity.arcsinh` (`✓ std3`).

*Citation.* Á. Baricz, B. A. Bhayo and M. Vuorinen (2015). *Turán Type Inequalities for Generalized Inverse Trigonometric Functions*. DOI: [10.2298/FIL1502303B](https://doi.org/10.2298/FIL1502303B). URL: <https://real.mtak.hu/27183/1/Generalized%20inverse%20trigonometric%20functions.pdf>.

*Commentary.*

For positive p and x the integral uses real powers and integrates with respect to length on [0,x]. The journal gives this defining formula on 0<x<1.

**Definition 1.2 (The journal's strict concavity sentence).**

$$claim = \forall x\in(0,1), p\mapsto\operatorname{arcsinh}\left(p, x\right)\quad\text{strictly concave on}\quad(0,\infty)$$

*Formalization.* `D5/S3/Analytic/Hyperbolic/BariczBhayoVuorinenArcsinhConcavity.claim` (`✓ std3`).

*Citation.* Á. Baricz, B. A. Bhayo and M. Vuorinen (2015). *Turán Type Inequalities for Generalized Inverse Trigonometric Functions*. DOI: [10.2298/FIL1502303B](https://doi.org/10.2298/FIL1502303B). URL: <https://real.mtak.hu/27183/1/Generalized%20inverse%20trigonometric%20functions.pdf>.

*Commentary.*

Conjecture 2.4, p. 306, asserts “For x ∈ (0, 1) fixed, the function p ↦ arcsinhₚ(x) is strictly concave on (0, ∞).” The function varies in p with x fixed.

**Theorem 1.3 (A reversed midpoint inequality at x = 1/4).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Hyperbolic/BariczBhayoVuorinenArcsinhConcavity.result` (`✓ std3`). ∎

*Resolves.* `Problems/baricz-bhayo-vuorinen-2015-arcsinh-concavity` (refuted) by `D5/S3/Analytic/Hyperbolic/BariczBhayoVuorinenArcsinhConcavity.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"baricz-bhayo-vuorinen-2015-arcsinh-concavity","declaration_gid":"D5/S3/Analytic/Hyperbolic/BariczBhayoVuorinenArcsinhConcavity.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Á. Baricz, B. A. Bhayo and M. Vuorinen (2015). *Turán Type Inequalities for Generalized Inverse Trigonometric Functions*. DOI: [10.2298/FIL1502303B](https://doi.org/10.2298/FIL1502303B). URL: <https://real.mtak.hu/27183/1/Generalized%20inverse%20trigonometric%20functions.pdf>.

*Commentary.*

For p,x>0, put m=min(x,1). On [0,m], the base 1+tᵖ is at most 2. For t>0, the square (t^(p/2)−1)² gives 1+tᵖ≥2t^(p/2). Raising both bounds to the negative exponent −1/p reverses the inequalities. Integration gives m·2^(−1/p)≤arcsinhₚ(x)≤2√x·2^(−1/p). The upper bound integrates t^(−1/2) over (0,x).

At x=1/4 the value at p=1/12 is at most 1/4096. The value at p=1/8 is at least 1/1024. The value at p=1/24 is nonnegative, so their average is at least 1/2048. The endpoint average exceeds the midpoint value by at least 1/4096, contrary even to non-strict concavity.

The journal also states the unit-step Turán inequality for p>1 and 0<x<1. The arXiv v1 ordinary-concavity sentence concerns p>1. Both assertions lie outside the scope of this refutation.

## References

- Truth anchor: `D5/S3/Analytic/Hyperbolic/BariczBhayoVuorinenArcsinhConcavity.arcsinh`
- Truth anchor: `D5/S3/Analytic/Hyperbolic/BariczBhayoVuorinenArcsinhConcavity.claim`
- Truth anchor: `D5/S3/Analytic/Hyperbolic/BariczBhayoVuorinenArcsinhConcavity.result`
