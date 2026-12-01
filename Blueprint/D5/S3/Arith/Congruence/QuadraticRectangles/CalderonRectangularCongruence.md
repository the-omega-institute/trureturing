# Calderon's Inert Quadratic Rectangular Congruence

## Abstract

Calderon's rectangular ratios satisfy the adjacent-scale congruence and converge in the integral order.

**Definition 1.1 (Embedding of the integral order).**

$$\forall p \in \mathrm{Nat},\; [\operatorname{Fact}\left(\operatorname{Prime}\left(p\right)\right)], \forall T \in \mathbb{Z},\; \forall N \in \mathbb{Z},\; \operatorname{hasType}\left(\operatorname{intoK}\left(p, T, N\right), \operatorname{RingHom}\left(\operatorname{R}\left(p, T, N\right), \operatorname{K}\left(p, T, N\right)\right)\right)$$

*Formalization.* `D5/S3/Arith/Congruence/QuadraticRectangles/CalderonRectangularCongruence.intoK` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kevin Calderon (2026). *Ljunggren–Jacobsthal and Bailey-Type Congruences for Rectangular Gaussian Binomial Coefficients*. DOI: [10.48550/arXiv.2608.00347](https://doi.org/10.48550/arXiv.2608.00347). URL: <https://arxiv.org/abs/2608.00347v1>.

*Commentary.*

For a prime p and integers T,N, R is the adjoin-root ring of X^2-TX+N over the p-adic integers. K is the quadratic algebra of the same polynomial over the p-adic field. The map uses the existing coordinate equivalence and includes each coordinate into the field. It is injective and sends the distinguished root to omega. Under Admissible, a square root of the discriminant in the p-adic field would be integral and would reduce to a square root modulo p. Completing the square then excludes a root of X^2-TX+N in the p-adic field, so K is a field.

**Definition 1.2 (Rectangular ratio in the basis (1, omega)).**

$$\forall p \in \mathrm{Nat},\; [\operatorname{Fact}\left(\operatorname{Prime}\left(p\right)\right)], \forall T \in \mathbb{Z},\; \forall N \in \mathbb{Z},\; [\operatorname{Fact}\left(\operatorname{Admissible}\left(p, T, N\right)\right)], \forall A \in \mathrm{Nat},\; \forall B \in \mathrm{Nat},\; \forall C \in \mathrm{Nat},\; \forall D \in \mathrm{Nat},\; \operatorname{sourceRatio}\left(p, T, N, A, B, C, D\right) = \frac{\prod_{\operatorname{zeroBasedGrid}\left(n, m, C, D\right)} (A + B \cdot omega - \left(n + m \cdot omega\right))}{\prod_{\operatorname{positiveGrid}\left(n, m, C, D\right)} (n + m \cdot omega)}$$

*Formalization.* `D5/S3/Arith/Congruence/QuadraticRectangles/CalderonRectangularCongruence.sourceRatio` (`✓ std3`).

*Citation.* Kevin Calderon (2026). *Ljunggren–Jacobsthal and Bailey-Type Congruences for Rectangular Gaussian Binomial Coefficients*. DOI: [10.48550/arXiv.2608.00347](https://doi.org/10.48550/arXiv.2608.00347). URL: <https://arxiv.org/abs/2608.00347v1>.

*Commentary.*

Equation (6.2) uses the fixed ordered basis (1, omega). The numerator subtracts n+m*omega from A+B*omega with 0 <= n < C and 0 <= m < D. The denominator uses 1 <= n <= C and 1 <= m <= D. Lean implements the latter by adding one to each Fin coordinate. The prime instance and Admissible provide the field operations used by the quotient. Every denominator factor has positive first coordinate.

**Theorem 1.3 (Convergence in the integral order).**

$$\forall p \in \mathrm{Nat},\; [\operatorname{Fact}\left(\operatorname{Prime}\left(p\right)\right)], \forall T \in \mathbb{Z},\; \forall N \in \mathbb{Z},\; \forall f \in \operatorname{Function}\left(\mathrm{Nat}, \operatorname{R}\left(p, T, N\right)\right),\; \forall l \in \operatorname{R}\left(p, T, N\right),\; (\operatorname{Tendsto}\left(f, atTop, \operatorname{nhds}\left(\operatorname{padicOrderTopology}\left(p, T, N\right), l\right)\right)) \Leftrightarrow (\forall n \in \mathrm{Nat},\; \exists j \in \mathrm{Nat},\; \forall k \in \mathrm{Nat},\; (j \le k) \Rightarrow (\operatorname{castR}\left(p\right)^{n} \mid \operatorname{f}\left(k\right) - l))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Congruence/QuadraticRectangles/CalderonRectangularCongruence.padicOrder_tendsto_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every prime p and integers T,N, take the topology induced by the two p-adic coordinates in the chosen basis. A sequence f tends to l precisely when for each n, all sufficiently late differences f(k)-l are divisible by p^n in R.

**Theorem 1.4 (Conjecture 6.4).**

$$\forall p \in \mathrm{Nat},\; [\operatorname{Fact}\left(\operatorname{Prime}\left(p\right)\right)], \forall T \in \mathbb{Z},\; \forall N \in \mathbb{Z},\; [\operatorname{Fact}\left(\operatorname{Admissible}\left(p, T, N\right)\right)], \forall A \in \mathrm{Nat},\; \forall B \in \mathrm{Nat},\; \forall C \in \mathrm{Nat},\; \forall D \in \mathrm{Nat},\; (((1 \le C) \land (1 \le D)) \land ((C \le A) \land (D \le B))) \Rightarrow ((\forall k \in \mathrm{Nat},\; (1 \le k) \Rightarrow (\exists w \in \operatorname{R}\left(p, T, N\right),\; \operatorname{sourceRatio}\left(p, T, N, p^{k} \cdot A, p^{k} \cdot B, p^{k} \cdot C, p^{k} \cdot D\right) - \operatorname{sourceRatio}\left(p, T, N, p^{k - 1} \cdot A, p^{k - 1} \cdot B, p^{k - 1} \cdot C, p^{k - 1} \cdot D\right) = \operatorname{intoK}\left(p, T, N, \operatorname{castR}\left(p\right)^{3 \cdot k} \cdot w\right))) \land (\exists f \in \operatorname{Function}\left(\mathrm{Nat}, \operatorname{R}\left(p, T, N\right)\right),\; \exists l \in \operatorname{R}\left(p, T, N\right),\; (\forall k \in \mathrm{Nat},\; \operatorname{sourceRatio}\left(p, T, N, p^{k} \cdot A, p^{k} \cdot B, p^{k} \cdot C, p^{k} \cdot D\right) = \operatorname{intoK}\left(p, T, N, \operatorname{f}\left(k\right)\right)) \land (\operatorname{Tendsto}\left(f, atTop, \operatorname{nhds}\left(\operatorname{padicOrderTopology}\left(p, T, N\right), l\right)\right))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Congruence/QuadraticRectangles/CalderonRectangularCongruence.conjecture64` (`✓ std3`). ∎

*Resolves.* `Problems/calderon-2026-quadratic-order-rectangular-congruence` (proved) by `D5/S3/Arith/Congruence/QuadraticRectangles/CalderonRectangularCongruence.conjecture64`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"calderon-2026-quadratic-order-rectangular-congruence","declaration_gid":"D5/S3/Arith/Congruence/QuadraticRectangles/CalderonRectangularCongruence.conjecture64","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Kevin Calderon (2026). *Ljunggren–Jacobsthal and Bailey-Type Congruences for Rectangular Gaussian Binomial Coefficients*. DOI: [10.48550/arXiv.2608.00347](https://doi.org/10.48550/arXiv.2608.00347). URL: <https://arxiv.org/abs/2608.00347v1>.

*Commentary.*

The source fixes integers T,N, a prime p > 5, negative discriminant T^2-4N, p not dividing the discriminant, and Legendre symbol -1. The four natural coordinates satisfy A >= C >= 1 and B >= D >= 1. The difference clause starts at k=1 and the lift is defined for every k, including zero. The map intoK is injective, so the difference witness gives divisibility of the difference of the integral lifts.

Calderon's Section 6.1 sketches the Newton-identity and translated-block reduction from the two reciprocal moments. Reversing the two numerator indices gives the translate by (A-C,B-D) of the positive denominator grid. Counting the simultaneous coordinate multiples of p gives integral lifts. The adjacent-scale recurrence cancels the common powers of p, leaving products of units. Both frozen moment bounds give the p^(3k) congruence on each translated unit block. Tiling the filtered rectangles and telescoping the differences give the claimed congruence and a Cauchy sequence in both complete p-adic coordinates.

For (T,N)=(0,1) and omega=i, the inert primes in scope are p > 5 with p congruent to 3 modulo 4. The Gaussian congruence and convergence are Calderon's Theorem 1.2 and Corollary 6.2. Lemma 2.1, Lemmas 3.2 and 3.3, and equation (3.8) supply the Gaussian antecedents for integrality, translated blocks and cancellation.

## References

- Truth anchor: `D5/S3/Arith/Congruence/QuadraticRectangles/CalderonRectangularCongruence.conjecture64`
- Truth anchor: `D5/S3/Arith/Congruence/QuadraticRectangles/CalderonRectangularCongruence.intoK`
- Truth anchor: `D5/S3/Arith/Congruence/QuadraticRectangles/CalderonRectangularCongruence.padicOrder_tendsto_iff`
- Truth anchor: `D5/S3/Arith/Congruence/QuadraticRectangles/CalderonRectangularCongruence.sourceRatio`
- Dependency: [D5/S3/Arith/Congruence/QuadraticOrderMoments/CalderonReciprocalMoments](../QuadraticOrderMoments/CalderonReciprocalMoments.md)
