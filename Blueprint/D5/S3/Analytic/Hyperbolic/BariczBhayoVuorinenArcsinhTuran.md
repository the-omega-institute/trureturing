# Strict Turán inequality for generalized arcsinh

## Abstract

An entropy gap proves the strict unit-step Turán inequality for generalized arcsinh.

**Theorem 1.1 (The unit-step Turán inequality).**

$$\forall p,x\in\mathbb{R},\quad1<p,\quad0<x<1\quad\Rightarrow\quad\operatorname{arcsinh}\left(p, x\right)^{2}>\operatorname{arcsinh}\left(p-1, x\right)\operatorname{arcsinh}\left(p+1, x\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Hyperbolic/BariczBhayoVuorinenArcsinhTuran.result` (`✓ std3`). ∎

*Resolves.* `Problems/baricz-bhayo-vuorinen-2015-arcsinh-turan` (proved) by `D5/S3/Analytic/Hyperbolic/BariczBhayoVuorinenArcsinhTuran.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"baricz-bhayo-vuorinen-2015-arcsinh-turan","declaration_gid":"D5/S3/Analytic/Hyperbolic/BariczBhayoVuorinenArcsinhTuran.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Á. Baricz, B. A. Bhayo and M. Vuorinen (2015). *Turán Type Inequalities for Generalized Inverse Trigonometric Functions*. DOI: [10.2298/FIL1502303B](https://doi.org/10.2298/FIL1502303B). URL: <https://real.mtak.hu/27183/1/Generalized%20inverse%20trigonometric%20functions.pdf>.

*Commentary.*

The result is the Turán inequality in Filomat Conjecture 2.4. For p>0, arcsinhₚ(x) is the integral of (1+tᵖ)^(−1/p) from 0 to x.

The change of variables t=exp(s) gives a kernel on s≤log(x). Weighted arithmetic–geometric mean bounds the kernel's logarithm by an affine function of s minus binary entropy divided by p. Choosing the equality weight at the interpolated point yields a positive correction from strict convexity of the reciprocal parameter.

Prékopa–Leindler bounds the geometric mean of the endpoint integrals by the integral of the penalized kernel. The penalty is strict on the half-line of integration, which has positive measure. At the midpoint of p−1 and p+1, squaring the resulting strict inequality gives the claimed formula.

## References

- Truth anchor: `D5/S3/Analytic/Hyperbolic/BariczBhayoVuorinenArcsinhTuran.result`
- Dependency: [D5/S3/Analytic/Hyperbolic/BariczBhayoVuorinenArcsinhConcavity](BariczBhayoVuorinenArcsinhConcavity.md)
- Dependency: [D5/S3/Arith/AbsoluteValues/Heights/PrekopaLeindler](../../Arith/AbsoluteValues/Heights/PrekopaLeindler.md)
