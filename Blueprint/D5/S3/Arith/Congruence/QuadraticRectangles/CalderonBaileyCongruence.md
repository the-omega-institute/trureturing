# Calderon's Rectangular Bailey Congruence

## Abstract

The rectangular ratio over an inert quadratic order satisfies Calderon's one-digit Bailey congruence.

**Theorem 1.1 (Conjecture 6.5).**

$$\forall p \in \mathrm{Nat},\; [\operatorname{Fact}\left(\operatorname{Prime}\left(p\right)\right)], \forall T \in \mathbb{Z},\; \forall N \in \mathbb{Z},\; [\operatorname{Fact}\left(\operatorname{Admissible}\left(p, T, N\right)\right)], \forall A \in \mathrm{Nat},\; \forall B \in \mathrm{Nat},\; \forall C \in \mathrm{Nat},\; \forall D \in \mathrm{Nat},\; \forall alpha \in \mathrm{Nat},\; \forall beta \in \mathrm{Nat},\; \forall gamma \in \mathrm{Nat},\; \forall delta \in \mathrm{Nat},\; ((1 \le C) \land ((1 \le D) \land ((C \le A) \land ((D \le B) \land ((1 \le gamma) \land ((1 \le delta) \land ((gamma \le alpha) \land ((delta \le beta) \land ((alpha < p) \land (beta < p)))))))))) \Rightarrow (\exists large \in \operatorname{R}\left(p, T, N\right),\; \exists coarse \in \operatorname{R}\left(p, T, N\right),\; \exists digit \in \operatorname{R}\left(p, T, N\right),\; (\operatorname{sourceRatio}\left(p, T, N, p \cdot A + alpha, p \cdot B + beta, p \cdot C + gamma, p \cdot D + delta\right) = \operatorname{intoK}\left(p, T, N, large\right)) \land ((\operatorname{sourceRatio}\left(p, T, N, A, B, C, D\right) = \operatorname{intoK}\left(p, T, N, coarse\right)) \land ((\operatorname{sourceRatio}\left(p, T, N, alpha, beta, gamma, delta\right) = \operatorname{intoK}\left(p, T, N, digit\right)) \land (\operatorname{castR}\left(p\right) \mid (large - coarse \cdot digit \cdot \operatorname{castR}\left(\operatorname{choose}\left(alpha, gamma\right)\right)^{D} \cdot \operatorname{castR}\left(\operatorname{choose}\left(beta, delta\right)\right)^{C})))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Congruence/QuadraticRectangles/CalderonBaileyCongruence.conjecture65` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kevin Calderon (2026). *Ljunggren–Jacobsthal and Bailey-Type Congruences for Rectangular Gaussian Binomial Coefficients*. DOI: [10.48550/arXiv.2608.00347](https://doi.org/10.48550/arXiv.2608.00347). URL: <https://arxiv.org/abs/2608.00347v1>.

*Commentary.*

The source fixes integers T and N and a prime p > 5 with negative discriminant T² − 4N, p not dividing the discriminant, and Legendre symbol −1. Each occurrence of sourceRatio is the full quotient in equation (6.2). The three equalities identify its lifts into the integral order. Divisibility by p is in that order, so the difference equals p times an element of the order.

The two strip evaluations are Calderon's equations (6.4) and (6.5). The residue of a digit-extended rectangle's unit product is the product of a complete-block term, two strip terms and a digit corner. The complete-block product is −1. The vertical and horizontal strip products use the factorials of the respective upper digits. Subtracting nested digits in the five-rectangle identity gives the ordinary binomial factors with exponents D and C.

The proof extracts the simultaneous coordinate multiples of p and cancels the coarse denominator factors and powers of p in the integral order before reduction. This leaves the whole coarse ratio as a factor, including when its residue is zero. The proof allows equal endpoints in either coordinate and both digits. A strip or corner of zero width has product one.

Issue #37209 records the prior full settlement. This formalization independently verifies that settlement using the same coordinate order, field embedding and rectangle integrality as the adjacent-scale congruence.

## References

- Truth anchor: `D5/S3/Arith/Congruence/QuadraticRectangles/CalderonBaileyCongruence.conjecture65`
- Dependency: [D5/S3/Arith/Congruence/QuadraticRectangles/CalderonRectangularCongruence](CalderonRectangularCongruence.md)
