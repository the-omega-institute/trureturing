# Dimitrov's Conjecture 9

## Abstract

The powered-sum Nesbitt lower bound holds for every n ≥ 2 and k ≥ 1.

**Definition 1.1 (Dimitrov Conjecture 9).**

$$\forall n \in \mathbb{N},\; (2 \le n) \Rightarrow (\forall k \in \mathbb{N},\; (1 \le k) \Rightarrow (\frac{((\operatorname{Nat}.\operatorname{totient}\left(n\right): \mathbb{R}))^{k} \cdot (((\operatorname{psi}\left(n\right): \mathbb{R}))^{k} + ((\operatorname{ArithmeticFunction}.\operatorname{sigma}\left(1, n\right): \mathbb{R}))^{k})}{((\operatorname{psi}\left(n\right): \mathbb{R}))^{k} \cdot (((\operatorname{Nat}.\operatorname{totient}\left(n\right): \mathbb{R}))^{k} + ((\operatorname{ArithmeticFunction}.\operatorname{sigma}\left(1, n\right): \mathbb{R}))^{k}) + ((\operatorname{ArithmeticFunction}.\operatorname{sigma}\left(1, n\right): \mathbb{R}))^{k} \cdot (((\operatorname{Nat}.\operatorname{totient}\left(n\right): \mathbb{R}))^{k} + ((\operatorname{psi}\left(n\right): \mathbb{R}))^{k})} + \frac{((\operatorname{psi}\left(n\right): \mathbb{R}))^{k} \cdot (((\operatorname{Nat}.\operatorname{totient}\left(n\right): \mathbb{R}))^{k} + ((\operatorname{ArithmeticFunction}.\operatorname{sigma}\left(1, n\right): \mathbb{R}))^{k})}{((\operatorname{Nat}.\operatorname{totient}\left(n\right): \mathbb{R}))^{k} \cdot (((\operatorname{psi}\left(n\right): \mathbb{R}))^{k} + ((\operatorname{ArithmeticFunction}.\operatorname{sigma}\left(1, n\right): \mathbb{R}))^{k}) + ((\operatorname{ArithmeticFunction}.\operatorname{sigma}\left(1, n\right): \mathbb{R}))^{k} \cdot (((\operatorname{Nat}.\operatorname{totient}\left(n\right): \mathbb{R}))^{k} + ((\operatorname{psi}\left(n\right): \mathbb{R}))^{k})} + \frac{((\operatorname{ArithmeticFunction}.\operatorname{sigma}\left(1, n\right): \mathbb{R}))^{k} \cdot (((\operatorname{Nat}.\operatorname{totient}\left(n\right): \mathbb{R}))^{k} + ((\operatorname{psi}\left(n\right): \mathbb{R}))^{k})}{((\operatorname{Nat}.\operatorname{totient}\left(n\right): \mathbb{R}))^{k} \cdot (((\operatorname{psi}\left(n\right): \mathbb{R}))^{k} + ((\operatorname{ArithmeticFunction}.\operatorname{sigma}\left(1, n\right): \mathbb{R}))^{k}) + ((\operatorname{psi}\left(n\right): \mathbb{R}))^{k} \cdot (((\operatorname{Nat}.\operatorname{totient}\left(n\right): \mathbb{R}))^{k} + ((\operatorname{ArithmeticFunction}.\operatorname{sigma}\left(1, n\right): \mathbb{R}))^{k})} \ge \frac{5 \cdot ((n: \mathbb{R}) - 1)^{2 \cdot k} + 5 \cdot (((n: \mathbb{R}))^{2} - 1)^{k} + 2 \cdot ((n: \mathbb{R}) + 1)^{2 \cdot k}}{(3 \cdot ((n: \mathbb{R}) - 1)^{k} + ((n: \mathbb{R}) + 1)^{k}) \cdot (((n: \mathbb{R}) - 1)^{k} + ((n: \mathbb{R}) + 1)^{k})}))$$

*Formalization.* `D5/S3/Arith/Divisors/DimitrovNesbittC9.claim` (`✓ std3`).

*Citation.* S. I. Dimitrov (2026). *Lower bounds on expressions depending on the functions φ(n), ψ(n) and σ(n), III*. URL: <https://arxiv.org/abs/2606.12484v1>.

*Commentary.*

The source introduces the display on page 5 with “For every integers k ≥ 1 and n ≥ 2, we have”. Nat.totient is Euler's totient. The prime-power product for psi is Dedekind's function, and ArithmeticFunction.sigma 1 sums the positive divisors. The displayed powers are taken after casting the function values and n to the reals.

**Theorem 1.2 (The full Conjecture 9 inequality).**

$$\forall n \in \mathbb{N},\; (2 \le n) \Rightarrow (\forall k \in \mathbb{N},\; (1 \le k) \Rightarrow (\frac{((\operatorname{Nat}.\operatorname{totient}\left(n\right): \mathbb{R}))^{k} \cdot (((\operatorname{psi}\left(n\right): \mathbb{R}))^{k} + ((\operatorname{ArithmeticFunction}.\operatorname{sigma}\left(1, n\right): \mathbb{R}))^{k})}{((\operatorname{psi}\left(n\right): \mathbb{R}))^{k} \cdot (((\operatorname{Nat}.\operatorname{totient}\left(n\right): \mathbb{R}))^{k} + ((\operatorname{ArithmeticFunction}.\operatorname{sigma}\left(1, n\right): \mathbb{R}))^{k}) + ((\operatorname{ArithmeticFunction}.\operatorname{sigma}\left(1, n\right): \mathbb{R}))^{k} \cdot (((\operatorname{Nat}.\operatorname{totient}\left(n\right): \mathbb{R}))^{k} + ((\operatorname{psi}\left(n\right): \mathbb{R}))^{k})} + \frac{((\operatorname{psi}\left(n\right): \mathbb{R}))^{k} \cdot (((\operatorname{Nat}.\operatorname{totient}\left(n\right): \mathbb{R}))^{k} + ((\operatorname{ArithmeticFunction}.\operatorname{sigma}\left(1, n\right): \mathbb{R}))^{k})}{((\operatorname{Nat}.\operatorname{totient}\left(n\right): \mathbb{R}))^{k} \cdot (((\operatorname{psi}\left(n\right): \mathbb{R}))^{k} + ((\operatorname{ArithmeticFunction}.\operatorname{sigma}\left(1, n\right): \mathbb{R}))^{k}) + ((\operatorname{ArithmeticFunction}.\operatorname{sigma}\left(1, n\right): \mathbb{R}))^{k} \cdot (((\operatorname{Nat}.\operatorname{totient}\left(n\right): \mathbb{R}))^{k} + ((\operatorname{psi}\left(n\right): \mathbb{R}))^{k})} + \frac{((\operatorname{ArithmeticFunction}.\operatorname{sigma}\left(1, n\right): \mathbb{R}))^{k} \cdot (((\operatorname{Nat}.\operatorname{totient}\left(n\right): \mathbb{R}))^{k} + ((\operatorname{psi}\left(n\right): \mathbb{R}))^{k})}{((\operatorname{Nat}.\operatorname{totient}\left(n\right): \mathbb{R}))^{k} \cdot (((\operatorname{psi}\left(n\right): \mathbb{R}))^{k} + ((\operatorname{ArithmeticFunction}.\operatorname{sigma}\left(1, n\right): \mathbb{R}))^{k}) + ((\operatorname{psi}\left(n\right): \mathbb{R}))^{k} \cdot (((\operatorname{Nat}.\operatorname{totient}\left(n\right): \mathbb{R}))^{k} + ((\operatorname{ArithmeticFunction}.\operatorname{sigma}\left(1, n\right): \mathbb{R}))^{k})} \ge \frac{5 \cdot ((n: \mathbb{R}) - 1)^{2 \cdot k} + 5 \cdot (((n: \mathbb{R}))^{2} - 1)^{k} + 2 \cdot ((n: \mathbb{R}) + 1)^{2 \cdot k}}{(3 \cdot ((n: \mathbb{R}) - 1)^{k} + ((n: \mathbb{R}) + 1)^{k}) \cdot (((n: \mathbb{R}) - 1)^{k} + ((n: \mathbb{R}) + 1)^{k})}))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Divisors/DimitrovNesbittC9.result` (`✓ std3`). ∎

*Resolves.* `Problems/dimitrov-2606-12484-conjecture-9` (proved) by `D5/S3/Arith/Divisors/DimitrovNesbittC9.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"dimitrov-2606-12484-conjecture-9","declaration_gid":"D5/S3/Arith/Divisors/DimitrovNesbittC9.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* S. I. Dimitrov (2026). *Lower bounds on expressions depending on the functions φ(n), ψ(n) and σ(n), III*. URL: <https://arxiv.org/abs/2606.12484v1>.

*Commentary.*

Write a, b and c for the powered totient, psi and divisor sum, and A=a(b+c), B=b(a+c), C=c(a+b). Let u=(n−1)^k and v=(n+1)^k. The arithmetic bounds give 0 < a ≤ u ≤ v ≤ b ≤ c. Applying mixed_bound with exponent one gives 0 < A ≤ B ≤ C and r ≤ B/A, with r=(u+v)/(2u) ≥ 1. The normalized Nesbitt bound in DimitrovNesbittC8 at x=B/A and y=C/A gives (4r²+r+1)/(2(r²+r)). Substitution gives the displayed lower bound, with (n²−1)^k=uv.

## References

- Truth anchor: `D5/S3/Arith/Divisors/DimitrovNesbittC9.claim`
- Truth anchor: `D5/S3/Arith/Divisors/DimitrovNesbittC9.result`
- Dependency: [D5/S3/Arith/Divisors/DimitrovNesbittC8](DimitrovNesbittC8.md)
