# Dimitrov's second pair-sum inequality

## Abstract

The powered pair-sum reciprocal-product bound for all n ≥ 2 and k ≥ 1.

**Definition 1.1 (The complete second conjecture).**

$$\forall n \in \mathbb{N},\; (2 \le n) \Rightarrow (\forall k \in \mathbb{N},\; (1 \le k) \Rightarrow ((((\operatorname{Nat}.\operatorname{totient}\left(n\right): \mathbb{R}) + (\operatorname{psi}\left(n\right): \mathbb{R}))^{k} + ((\operatorname{Nat}.\operatorname{totient}\left(n\right): \mathbb{R}) + (\operatorname{ArithmeticFunction}.\operatorname{sigma}\left(1, n\right): \mathbb{R}))^{k} + ((\operatorname{psi}\left(n\right): \mathbb{R}) + (\operatorname{ArithmeticFunction}.\operatorname{sigma}\left(1, n\right): \mathbb{R}))^{k}) \cdot (\frac{1}{((\operatorname{Nat}.\operatorname{totient}\left(n\right): \mathbb{R}) + (\operatorname{psi}\left(n\right): \mathbb{R}))^{k}} + \frac{1}{((\operatorname{Nat}.\operatorname{totient}\left(n\right): \mathbb{R}) + (\operatorname{ArithmeticFunction}.\operatorname{sigma}\left(1, n\right): \mathbb{R}))^{k}} + \frac{1}{((\operatorname{psi}\left(n\right): \mathbb{R}) + (\operatorname{ArithmeticFunction}.\operatorname{sigma}\left(1, n\right): \mathbb{R}))^{k}}) \ge \frac{5 \cdot ((n: \mathbb{R}))^{k} \cdot ((n: \mathbb{R}) + 1)^{k} + 2 \cdot ((n: \mathbb{R}) + 1)^{2 \cdot k} + 2 \cdot ((n: \mathbb{R}))^{2 \cdot k}}{((n: \mathbb{R}))^{k} \cdot ((n: \mathbb{R}) + 1)^{k}}))$$

*Formalization.* `D5/S3/Arith/Divisors/DimitrovPairSumC2.claim` (`✓ std3`).

*Citation.* S. I. Dimitrov (2026). *Lower bounds on expressions depending on the functions φ(n), ψ(n) and σ(n), III*. URL: <https://arxiv.org/abs/2606.12484v1>.

*Commentary.*

Conjecture 2 of arXiv:2606.12484v1 quantifies integers n at least two and k at least one. Nat.totient is Euler's function, psi is Dedekind's prime-power product, and ArithmeticFunction.sigma 1 is the sum of positive divisors. Each entire pair sum is raised to k, and every quotient is real.

**Theorem 1.2 (The full second inequality).**

$$\forall n \in \mathbb{N},\; (2 \le n) \Rightarrow (\forall k \in \mathbb{N},\; (1 \le k) \Rightarrow ((((\operatorname{Nat}.\operatorname{totient}\left(n\right): \mathbb{R}) + (\operatorname{psi}\left(n\right): \mathbb{R}))^{k} + ((\operatorname{Nat}.\operatorname{totient}\left(n\right): \mathbb{R}) + (\operatorname{ArithmeticFunction}.\operatorname{sigma}\left(1, n\right): \mathbb{R}))^{k} + ((\operatorname{psi}\left(n\right): \mathbb{R}) + (\operatorname{ArithmeticFunction}.\operatorname{sigma}\left(1, n\right): \mathbb{R}))^{k}) \cdot (\frac{1}{((\operatorname{Nat}.\operatorname{totient}\left(n\right): \mathbb{R}) + (\operatorname{psi}\left(n\right): \mathbb{R}))^{k}} + \frac{1}{((\operatorname{Nat}.\operatorname{totient}\left(n\right): \mathbb{R}) + (\operatorname{ArithmeticFunction}.\operatorname{sigma}\left(1, n\right): \mathbb{R}))^{k}} + \frac{1}{((\operatorname{psi}\left(n\right): \mathbb{R}) + (\operatorname{ArithmeticFunction}.\operatorname{sigma}\left(1, n\right): \mathbb{R}))^{k}}) \ge \frac{5 \cdot ((n: \mathbb{R}))^{k} \cdot ((n: \mathbb{R}) + 1)^{k} + 2 \cdot ((n: \mathbb{R}) + 1)^{2 \cdot k} + 2 \cdot ((n: \mathbb{R}))^{2 \cdot k}}{((n: \mathbb{R}))^{k} \cdot ((n: \mathbb{R}) + 1)^{k}}))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Divisors/DimitrovPairSumC2.result` (`✓ std3`). ∎

*Resolves.* `Problems/dimitrov-2606-12484-conjecture-2` (proved) by `D5/S3/Arith/Divisors/DimitrovPairSumC2.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"dimitrov-2606-12484-conjecture-2","declaration_gid":"D5/S3/Arith/Divisors/DimitrovPairSumC2.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* S. I. Dimitrov (2026). *Lower bounds on expressions depending on the functions φ(n), ψ(n) and σ(n), III*. URL: <https://arxiv.org/abs/2606.12484v1>.

*Acknowledgement.* Michael Mazur (2026). *A ratio-constrained three-term reciprocal-product inequality*. URL: <https://github.com/pro20541/dimitrov-conjectures-lean/blob/95809b59deefd8dfad81e398250aedd7e1aea3b3/FrontierMathLean/ThreeTermInequality.lean>.

*Commentary.*

Let x=φ(n)+ψ(n), y=φ(n)+σ(n), z=ψ(n)+σ(n) and q=(n+1)/n. Totient positivity and the arithmetic bounds give 0<x≤y and z>0. The first projection of DimitrovPsiSigmaSeparation.separation gives q≤z/y. Raising to k gives 0<X≤Y≤Z and q^k≤Z/Y, where X=x^k, Y=y^k and Z=z^k. Apply DimitrovLowerBoundsC4C5.ordered_reciprocal_bound to Z⁻¹, Y⁻¹, X⁻¹ with threshold q^k, since Y⁻¹/Z⁻¹=Z/Y. The reciprocal product is invariant under inversion and permutation. Apply the port of FrontierMathLean.paper_bound_eq_normalized at u=n, v=n+1 and the same k to obtain the displayed bound. Michael Mazur directed the upstream Lean development. This project adapted the upstream reciprocal-product inequality into the ordered supplier and ported the normalization lemma under Apache-2.0.

## References

- Truth anchor: `D5/S3/Arith/Divisors/DimitrovPairSumC2.claim`
- Truth anchor: `D5/S3/Arith/Divisors/DimitrovPairSumC2.result`
- Dependency: [D5/S3/Arith/Divisors/DimitrovPsiSigmaSeparation](DimitrovPsiSigmaSeparation.md)
