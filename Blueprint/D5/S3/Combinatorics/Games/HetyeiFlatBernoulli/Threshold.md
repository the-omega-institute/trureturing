# The flat Bernoulli cutoff

## Abstract

The sharp eventual rank cutoff for Hetyei’s flat Bernoulli game.

**Theorem 1.1 (The least cutoff is twelve).**

$$(\forall n\in\mathbb{N}, 12\leq n\implies\kappa(n)<n\,\kappa(n - 1))\land(11\,\kappa(10)<\kappa(11))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Games/HetyeiFlatBernoulli/Threshold.flatBernoulli_sharp_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Gábor Hetyei (2010). *Enumeration by kernel positions for strongly Bernoulli type truncation games on words*. DOI: [10.1016/j.jcta.2010.01.003](https://doi.org/10.1016/j.jcta.2010.01.003). URL: <https://arxiv.org/abs/0912.0573v1>.

*Commentary.*

Hetyei, arXiv:0912.0573v1, Conjecture 6.10 asks for κ(n) < n κ(n−1) at every rank n ≥ 12. The second conjunct gives the strict reversal at rank eleven. The recurrence gives κ(10) = 813840 and κ(11) = 9057312, so the latter exceeds eleven times the former by 105072.

The first differences c of the factorial-normalized counts satisfy a finite inverse convolution with the sequence 1, 1, 1/2, 1/3, …. For the operator Tf(x) = x f(x) − ∫₀¹ f, the same convolution gives c(n+1) = −∫₀¹ Tⁿ1. The pairing integrates the product over [0, 1]. Scaling T by ρ = exp(1)−1 gives eigenvalue −1 on the function 1/(1+ρx) restricted to that interval. On its orthogonal complement the scaled operator has a nonnegative quadratic form.

The projection of 1 onto the eigenfunction gives odd coefficients strictly negative. On the remaining component, the quadratic form on differences of powers gives convexity of the odd moments, hence concavity of the scaled even coefficients. The kernel computes 10! c(10) = 9552 and 12! c(12) = −519312. The negative slope between these even indices forces every later even coefficient to be negative. The sign of c(n−1) is the sign of κ(n) − n κ(n−1) for n ≥ 2.

## References

- Truth anchor: `D5/S3/Combinatorics/Games/HetyeiFlatBernoulli/Threshold.flatBernoulli_sharp_threshold`
- Dependency: [D5/S3/Combinatorics/Games/HetyeiFlatBernoulli/Game](Game.md)
