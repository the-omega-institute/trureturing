# Retained Theta Mellin Series

## Abstract

Retained theta Mellin series

**Theorem 1.1 (Exact retained series and finite truncation bound).**

$$\begin{aligned}\forall j:\operatorname{Fin}\left(2\right), c:\mathbb{N}\to \mathbb{C}, s:\mathbb{C}, T,p:\mathbb{R},\\(\forall n:\mathbb{N}, \left\lVert c\left(n\right) \right\rVert\leq 1) \land 0<T \land 1<p \land \Re\left(s\right)<p \longrightarrow\\\operatorname{let} A\left(n\right):=c\left(n\right) n^{-s} \int_{u>\frac{n}{T}} u^{s-1} g_{j}\left(u\right)\,du,\\\operatorname{let} I:=\int_{t>T^{-1}} t^{s-1} \theta_{j,c}\left(t\right)\,dt,\\\operatorname{HasSum}\left(n:\mathbb{N}_{pos} \mapsto A\left(n\right), I\right) \land \\(\forall N:\mathbb{N}, 1\leq N \longrightarrow \left\lVert I-\sum_{1\leq n\leq N} A\left(n\right) \right\rVert\leq \frac{3 p^{p} T^{p-\Re\left(s\right)} N^{1-p}}{(p-\Re\left(s\right))(p-1)})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/GRH/Lib/Analytic/DirichletTheta/RetainedMellin.hasSum_retained_mellin_gaussianTheta_and_tail_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here gⱼ(u) is gaussianMonomial j u, given by uʲ exp(−πu²). The theta function is gaussianTheta j c t, the sum of c(n) gⱼ(nt) over positive natural numbers. The integrals use real Lebesgue measure. The powers appearing in the integrands and n^(−s) are complex powers. The powers in the error bound are real.

The existing Gaussian estimate yields |gⱼ(u)| ≤ 3 p^p u^(−p) for u > 0. Integrating the weighted bound from 1/T gives a norm integral at most 3 p^p T^(p−Re(s)) n^(−p)/(p−Re(s)) for the nth summand. This bound is summable because p > 1, which allows termwise integration. The substitution u = nt produces each term A(n).

Subtracting the finite sum leaves the terms with n > N. The norm of this tail is bounded by the same coefficient majorant, using the decreasing power integral ∫_N^∞ x^(−p) dx = N^(1−p)/(p−1). [Source derivation](https://github.com/the-omega-institute/trureturing-requests/issues/764#issuecomment-7252281321)

## References

- Truth anchor: `D5/S3/Zeros/GRH/Lib/Analytic/DirichletTheta/RetainedMellin.hasSum_retained_mellin_gaussianTheta_and_tail_bound`
- Dependency: [D5/S3/Zeros/GRH/Lib/Analytic/DirichletTheta/MellinTheta](MellinTheta.md)
