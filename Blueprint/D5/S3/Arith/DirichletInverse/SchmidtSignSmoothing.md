# Cofinal sign oscillation for Schmidt's partition convolutions

## Abstract

Both partition transforms of the Dirichlet inverse oscillate cofinally for each Schmidt sign regime.

Schmidt's Definitions 1.96–1.98 and Conjecture 1.99 concern the signs of two partition convolutions of Dirichlet inverses. Clauses C.1 and C.2 use constant-sign inputs. Clauses C.3 and C.4 use inputs taking both signs. [Thesis, printed p. 90](https://arxiv.org/pdf/2209.12287v1#page=107) · [Printed p. 91](https://arxiv.org/pdf/2209.12287v1#page=108)

**Definition 1.1 (Integer-valued arithmetic functions).**

$$AF = \operatorname{ArithmeticFunction}\left(\mathbb{Z}\right)$$

*Formalization.* `D5/S3/Arith/DirichletInverse/SchmidtSignSmoothing.AF` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Maxie Dion Schmidt (2022). *Factorization Theorems and Canonical Representations for Generating Functions of Special Sums*. DOI: [10.48550/arXiv.2209.12287](https://doi.org/10.48550/arXiv.2209.12287). URL: <https://arxiv.org/abs/2209.12287v1>.

*Commentary.*

Arithmetic functions have value zero at index zero and are integer-valued on the positive integers. Their multiplication is Dirichlet convolution.

**Definition 1.2 (Distinct-part Euler product).**

$$\forall n \in \mathbb{N},\; \left(p_{1}\right)\left(n\right) = [q^{n}] \prod_{1 \le m} (1 + q^{m})$$

*Formalization.* `D5/S3/Arith/DirichletInverse/SchmidtSignSmoothing.p1` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Maxie Dion Schmidt (2022). *Factorization Theorems and Canonical Representations for Generating Functions of Special Sums*. DOI: [10.48550/arXiv.2209.12287](https://doi.org/10.48550/arXiv.2209.12287). URL: <https://arxiv.org/abs/2209.12287v1>.

*Commentary.*

The first kernel is the coefficient of the product of the factors one plus q to the m over positive integers m in the coefficientwise topology on integer formal power series.

**Definition 1.3 (Reciprocal Euler product).**

$$\forall n \in \mathbb{N},\; \left(p_{2}\right)\left(n\right) = [q^{n}] \prod_{1 \le m} (1 + q^{m})^{-1}$$

*Formalization.* `D5/S3/Arith/DirichletInverse/SchmidtSignSmoothing.p2` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Maxie Dion Schmidt (2022). *Factorization Theorems and Canonical Representations for Generating Functions of Special Sums*. DOI: [10.48550/arXiv.2209.12287](https://doi.org/10.48550/arXiv.2209.12287). URL: <https://arxiv.org/abs/2209.12287v1>.

*Commentary.*

Each reciprocal factor is the formal geometric sum in minus q to the m. The difference of each factor from one starts in degree at least m, so the products exist coefficientwise. Both constant coefficients are one.

**Definition 1.4 (First partition convolution).**

$$\forall g \in \operatorname{ArithmeticFunction}\left(\mathbb{Z}\right),\; \forall n \in \mathbb{N},\; \left(s_{1}\right)\left(g, n\right) = \sum_{j = 1}^{n} g\left(j\right) \cdot \left(p_{1}\right)\left(n - j\right)$$

*Formalization.* `D5/S3/Arith/DirichletInverse/SchmidtSignSmoothing.s1` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Maxie Dion Schmidt (2022). *Factorization Theorems and Canonical Representations for Generating Functions of Special Sums*. DOI: [10.48550/arXiv.2209.12287](https://doi.org/10.48550/arXiv.2209.12287). URL: <https://arxiv.org/abs/2209.12287v1>.

*Commentary.*

The arithmetic input is summed over positive indices up to and including n.

**Definition 1.5 (Parity-twisted partition convolution).**

$$\forall g \in \operatorname{ArithmeticFunction}\left(\mathbb{Z}\right),\; \forall n \in \mathbb{N},\; \left(s_{2}\right)\left(g, n\right) = (-1)^{n} \cdot (\sum_{j = 1}^{n} g\left(j\right) \cdot \left(p_{2}\right)\left(n - j\right))$$

*Formalization.* `D5/S3/Arith/DirichletInverse/SchmidtSignSmoothing.s2` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Maxie Dion Schmidt (2022). *Factorization Theorems and Canonical Representations for Generating Functions of Special Sums*. DOI: [10.48550/arXiv.2209.12287](https://doi.org/10.48550/arXiv.2209.12287). URL: <https://arxiv.org/abs/2209.12287v1>.

*Commentary.*

The factor minus one to the n multiplies the entire second sum.

**Definition 1.6 (Cofinal strict signs).**

$$\forall S \in \mathbb{N} \to \mathbb{Z},\; \operatorname{BothSigns}\left(S\right) \Leftrightarrow (\forall N \in \mathbb{N},\; (\exists n \in \mathbb{N},\; N < n \land 0 < S\left(n\right)) \land (\exists n \in \mathbb{N},\; N < n \land S\left(n\right) < 0))$$

*Formalization.* `D5/S3/Arith/DirichletInverse/SchmidtSignSmoothing.BothSigns` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Maxie Dion Schmidt (2022). *Factorization Theorems and Canonical Representations for Generating Functions of Special Sums*. DOI: [10.48550/arXiv.2209.12287](https://doi.org/10.48550/arXiv.2209.12287). URL: <https://arxiv.org/abs/2209.12287v1>.

*Commentary.*

For each cutoff there is a strictly positive value and a strictly negative value, both later than the cutoff.

**Definition 1.7 (Failed sign cutoffs).**

$$\forall S \in \mathbb{N} \to \mathbb{Z},\; \operatorname{BadCutoffs}\left(S\right) = \{N \in \mathbb{N} \mid 1 \le N \land \left(\neg (\exists c \in \mathbb{Z},\; \forall n \in \mathbb{N},\; N \le n \Rightarrow \operatorname{sign}\left(S\left(n\right)\right) = c)\right)\}$$

*Formalization.* `D5/S3/Arith/DirichletInverse/SchmidtSignSmoothing.BadCutoffs` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Maxie Dion Schmidt (2022). *Factorization Theorems and Canonical Representations for Generating Functions of Special Sums*. DOI: [10.48550/arXiv.2209.12287](https://doi.org/10.48550/arXiv.2209.12287). URL: <https://arxiv.org/abs/2209.12287v1>.

*Commentary.*

A positive integer is in this set when the sequence's Int.sign fails to be constant from that index onward.

**Definition 1.8 (Properties shared by the two counterexamples).**

$$\forall f \in \operatorname{ArithmeticFunction}\left(\mathbb{Z}\right),\; \forall g \in \operatorname{ArithmeticFunction}\left(\mathbb{Z}\right),\; \operatorname{SourceCounterexample}\left(f, g\right) \Leftrightarrow (f\left(1\right) = 1 \land (\forall a \in \mathbb{N},\; \forall b \in \mathbb{N},\; f\left(a \cdot b\right) = f\left(a\right) \cdot f\left(b\right)) \land (\forall n \in \mathbb{N},\; 0 < n \Rightarrow f\left(n\right) \ne 0) \land (\exists n \in \mathbb{N},\; 0 < n \land f\left(n\right) \ne f\left(1\right)) \land g = \operatorname{pmul}\left(\mu, f\right) \land (\exists u \in \operatorname{Invertible}\left(f\left(1\right)\right),\; g = \operatorname{dirichletInverse}\left(f, u\right)) \land f * g = 1 \land g * f = 1 \land \operatorname{BothSigns}\left(\left(s_{1}\right)\left(g\right)\right) \land \operatorname{BothSigns}\left(\left(s_{2}\right)\left(g\right)\right) \land \neg \operatorname{BddAbove}\left(\operatorname{BadCutoffs}\left(\left(s_{1}\right)\left(g\right)\right)\right) \land \neg \operatorname{BddAbove}\left(\operatorname{BadCutoffs}\left(\left(s_{2}\right)\left(g\right)\right)\right))$$

*Formalization.* `D5/S3/Arith/DirichletInverse/SchmidtSignSmoothing.SourceCounterexample` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Maxie Dion Schmidt (2022). *Factorization Theorems and Canonical Representations for Generating Functions of Special Sums*. DOI: [10.48550/arXiv.2209.12287](https://doi.org/10.48550/arXiv.2209.12287). URL: <https://arxiv.org/abs/2209.12287v1>.

*Commentary.*

The input is normalized, completely multiplicative, nowhere zero on the positive integers, and nonconstant. The output is the pointwise product of the input and the Möbius function. It is the Dirichlet inverse and is inverse under convolution in both orders. Each transformed output has cofinal strict signs and an unbounded set of failed cutoffs.

**Theorem 1.9 (Two inputs refute all four clauses).**

$$(\exists f \in \operatorname{ArithmeticFunction}\left(\mathbb{Z}\right),\; \exists g \in \operatorname{ArithmeticFunction}\left(\mathbb{Z}\right),\; \operatorname{SourceCounterexample}\left(f, g\right) \land (\forall n \in \mathbb{N},\; 0 < n \Rightarrow 0 < f\left(n\right))) \land (\exists f \in \operatorname{ArithmeticFunction}\left(\mathbb{Z}\right),\; \exists g \in \operatorname{ArithmeticFunction}\left(\mathbb{Z}\right),\; \operatorname{SourceCounterexample}\left(f, g\right) \land (f\left(2\right) = -1))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/DirichletInverse/SchmidtSignSmoothing.conjecture_1_99_counterexamples` (`✓ std3`). ∎

*Resolves.* `Problems/schmidt-2022-sign-smoothing-conjecture-1-99` (refuted) by `D5/S3/Arith/DirichletInverse/SchmidtSignSmoothing.conjecture_1_99_counterexamples`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"schmidt-2022-sign-smoothing-conjecture-1-99","declaration_gid":"D5/S3/Arith/DirichletInverse/SchmidtSignSmoothing.conjecture_1_99_counterexamples","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Maxie Dion Schmidt (2022). *Factorization Theorems and Canonical Representations for Generating Functions of Special Sums*. DOI: [10.48550/arXiv.2209.12287](https://doi.org/10.48550/arXiv.2209.12287). URL: <https://arxiv.org/abs/2209.12287v1>.

*Commentary.*

The first witness is positive at every positive index. The second takes opposite signs at one and two. Cofinal strict signs make every positive cutoff fail for both transforms of each witness. Thus both sets of failed cutoffs have no finite upper bound, refuting the boundedness required in each clause independently of the sign convention at zero.

Definition 1.98 takes the supremum Mᵢ of the failed positive cutoffs. In C.1–C.4 the thesis prints sgn(f(Mᵢ[f⁻¹])) on the left of the sign equation. The right-hand sides at f(1) = 1 are, in order, −1, +1, +1, −1. When the input is everywhere positive and M₁ is a positive integer, the printed left-hand side of C.1 is positive. Definition 1.98 supplies no positive integer argument for an empty failed-cutoff set. The Lean endpoint concerns the absence of an upper bound for the failed cutoffs. It requires no evaluation of the nested sign expressions.

Start with weight one at odd primes and weight one or minus one at two. At each stage choose odd primes p and q beyond the previous cutoff with p less than q. Give them a common positive integer weight T. The Möbius-weighted diagonal term is −T at p and T² at pq. The lower terms at p are unchanged. At pq each lower term with nonzero Möbius value contains at most one new prime factor and hence grows at most linearly in T. One sufficiently large T gives the desired signs at both indices for both kernels. The two odd indices reverse the signs in the second transform.

Stages preserve all earlier weights through the preceding cutoff. The final weight at an index r is read at stage r. Prime factorization then gives one arithmetic function for each seed that preserves every earlier row. The Möbius–zeta identity and complete multiplicativity identify the pointwise Möbius product with the Dirichlet inverse.

## References

- Truth anchor: `D5/S3/Arith/DirichletInverse/SchmidtSignSmoothing.AF`
- Truth anchor: `D5/S3/Arith/DirichletInverse/SchmidtSignSmoothing.BadCutoffs`
- Truth anchor: `D5/S3/Arith/DirichletInverse/SchmidtSignSmoothing.BothSigns`
- Truth anchor: `D5/S3/Arith/DirichletInverse/SchmidtSignSmoothing.SourceCounterexample`
- Truth anchor: `D5/S3/Arith/DirichletInverse/SchmidtSignSmoothing.conjecture_1_99_counterexamples`
- Truth anchor: `D5/S3/Arith/DirichletInverse/SchmidtSignSmoothing.p1`
- Truth anchor: `D5/S3/Arith/DirichletInverse/SchmidtSignSmoothing.p2`
- Truth anchor: `D5/S3/Arith/DirichletInverse/SchmidtSignSmoothing.s1`
- Truth anchor: `D5/S3/Arith/DirichletInverse/SchmidtSignSmoothing.s2`
