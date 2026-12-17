# Ordered scalar null polynomials need not form an ideal

## Abstract

Ordered scalar null polynomials can fail ideal closure in three variables over the two-element field.

**Definition 1.1 (Al-Maktry–Günay Question 5.8).**

$$\operatorname{Question58} = \forall k \in \mathbb{N}, \forall R, A, (3 \le k \land \operatorname{CommRing}\left(R\right) \land \operatorname{NoncommAlg}\left(R, A\right)) \implies \operatorname{IsIdeal}\left(\operatorname{Null}\left(R, k, A\right)\right)$$

*Formalization.* `D5/S3/Algebra/OrderedNullPolynomialRefutation.Question58` (`✓ std3`).

*Citation.* Amr Ali Abdulkader Al-Maktry and Gülizar Günay (2026). *Scalar polynomial functions of triangular matrices over finite fields*. DOI: [10.48550/arXiv.2612.15468](https://doi.org/10.48550/arXiv.2612.15468). URL: <https://arxiv.org/abs/2612.15468v1>.

*Commentary.*

Convention 5.1 evaluates a commutative monomial by multiplying the substituted powers in increasing variable index, with the image of its scalar coefficient on the left. The Lean index 0 corresponds to the paper’s first variable. Definition 5.6 requires vanishing on every tuple in the algebra.

For every natural number k at least three, every commutative ring R, and every associative unital noncommutative R-algebra A with central scalars, the proposed ideal property says that the set of scalar null polynomials equals the carrier of an ideal in the commutative polynomial ring in k variables.

**Theorem 1.2 (A null polynomial whose middle-variable multiple is non-null).**

$$\neg (\forall k \in \mathbb{N}, \forall R, A, (3 \le k \land \operatorname{CommRing}\left(R\right) \land \operatorname{NoncommAlg}\left(R, A\right)) \implies \operatorname{IsIdeal}\left(\operatorname{Null}\left(R, k, A\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/OrderedNullPolynomialRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/al-maktry-gunay-2026-question-5-8` (refuted) by `D5/S3/Algebra/OrderedNullPolynomialRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"al-maktry-gunay-2026-question-5-8","declaration_gid":"D5/S3/Algebra/OrderedNullPolynomialRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Amr Ali Abdulkader Al-Maktry and Gülizar Günay (2026). *Scalar polynomial functions of triangular matrices over finite fields*. DOI: [10.48550/arXiv.2612.15468](https://doi.org/10.48550/arXiv.2612.15468). URL: <https://arxiv.org/abs/2612.15468v1>.

*Commentary.*

Work over the two-element field and use three variables. The algebra has two vertices, a loop u at vertex 0, an arrow a from 0 to 1, and an arrow b back to 0. Its 43 coordinates are the two vertices, the distinct proper positive-length factors of uuabuuab and uabababu, and a single top coordinate for the two full paths.

Multiplication sums coefficient products over the cuts of each path. The top coordinate uses the interior cuts of both words and one cut at each endpoint. Finite checks establish the associativity and unit laws on the cut lists, and the coefficient identities extend those laws to all algebra elements. The vertex-0 idempotent and the arrow a witness noncommutativity.

Put p(T) = (T² + T)⁴ and F = p(x₁)p(x₃). For arbitrary s, the vertex coordinates of s² + s vanish, so p(s) starts in degree four. In p(s)p(t) the only possible contributions are the top cuts uuab | uuab and uaba | babu. Each half contributes the product of the three degree-one arrow coefficients of the corresponding quadratic. Repetition of an arrow leaves its coefficient unchanged over the two-element field. The two contributions cancel for every s and t, so F vanishes on every tuple.

Ordered evaluation of x₂F at (s, e₀, s) is p(s)e₀p(s). With s = u + a + b, insertion of the vertex-0 idempotent keeps the first cut and deletes the second, leaving the nonzero top basis vector. Closure under multiplication by x₂ therefore fails.

## References

- Truth anchor: `D5/S3/Algebra/OrderedNullPolynomialRefutation.Question58`
- Truth anchor: `D5/S3/Algebra/OrderedNullPolynomialRefutation.result`
