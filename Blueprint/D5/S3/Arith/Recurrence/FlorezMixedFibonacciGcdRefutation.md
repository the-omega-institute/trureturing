# A mixed Lucas and Fibonacci polynomial gcd

## Abstract

Non-equivalent Lucas and Fibonacci type polynomials can have a degree-two gcd.

**Definition 1.1 (The proposed answer to question (1)).**

Lean statement: `D5/S3/Arith/Recurrence/FlorezMixedFibonacciGcdRefutation.claim`

*Formalization.* `D5/S3/Arith/Recurrence/FlorezMixedFibonacciGcdRefutation.claim` (`✓ std3`).

*Citation.* Rigoberto Flórez, Robinson A. Higuita, and Antara Mukherjee (2019). *Characterization of the strong divisibility property for generalized Fibonacci polynomials*. DOI: [10.48550/arXiv.1701.06722](https://doi.org/10.48550/arXiv.1701.06722). URL: <https://arxiv.org/abs/1701.06722v2>.

*Commentary.*

In ℤ[X], each sequence satisfies Gₙ₊₂ = dGₙ₊₁ + gGₙ with nonzero d and g of gcd 1. The Lucas initials obey 2p₁ = p₀d with p₀ a nonzero integer dividing 2 and p₁ nonzero. The gcd of p₀ with each of p₁, d and g is 1. The Fibonacci initials are 0 and 1.

For distinct recurrence pairs (d, g) and all positive indices k and m, the proposed answer requires gcd(Lₖ, Fₘ) to be associated to 1 or X.

**Theorem 1.2 (A common quadratic term).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/FlorezMixedFibonacciGcdRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/florez-higuita-mukherjee-mixed-fibonacci-gcd` (refuted) by `D5/S3/Arith/Recurrence/FlorezMixedFibonacciGcdRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"florez-higuita-mukherjee-mixed-fibonacci-gcd","declaration_gid":"D5/S3/Arith/Recurrence/FlorezMixedFibonacciGcdRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Rigoberto Flórez, Robinson A. Higuita, and Antara Mukherjee (2019). *Characterization of the strong divisibility property for generalized Fibonacci polynomials*. DOI: [10.48550/arXiv.1701.06722](https://doi.org/10.48550/arXiv.1701.06722). URL: <https://arxiv.org/abs/1701.06722v2>.

*Commentary.*

Take Lucas data (p₀, p₁, d, g) = (2, X, X, 1) and Fibonacci data (0, 1, X, 2). The recurrence pairs differ in g. The polynomial X is irreducible and cannot divide the constant 2, whose constant coefficient is nonzero. Thus gcd(X, 2) = 1 in ℤ[X]. The Lucas coefficient g = 1 is coprime to both p₀ and d.

The recurrence gives L₂ = F₃ = X² + 2. This degree-two polynomial divides their gcd. Association to 1 or X would make it divide a nonzero polynomial of degree zero or one, contradicting the degree bound for divisors.

## References

- Truth anchor: `D5/S3/Arith/Recurrence/FlorezMixedFibonacciGcdRefutation.claim`
- Truth anchor: `D5/S3/Arith/Recurrence/FlorezMixedFibonacciGcdRefutation.result`
