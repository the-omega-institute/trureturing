# The ultra-Euclidean refinement conjecture

## Abstract

Centered support windows on binary Laurent polynomials give an ultra-Euclidean function whose refinement violates the max inequality.

**Definition 1.1 (Euclidean division).**

$$\operatorname{Euclidean}\left(f\right) \iff \forall (a: R) (b: R), b \neq 0 \to \exists (q: R) (r: R), a = q \times b + r \land (r = 0 \lor (r \neq 0 \land \operatorname{f}\left(r\right) < \operatorname{f}\left(b\right)))$$

*Formalization.* `D5/S0/Certificates/Algebra/SekhonUltraEuclideanRefutation.Euclidean` (`✓ std3`).

*Citation.* Senan Sekhon (2026). *A Necessary and Sufficient Condition for Uniqueness of Euclidean Division*. DOI: [10.48550/arXiv.2604.24399](https://doi.org/10.48550/arXiv.2604.24399). URL: <https://arxiv.org/abs/2604.24399v2>.

*Commentary.*

Definition 2.1, printed p. 2. R is a commutative ring and f takes natural values on the nonzero subtype. The proof of nonzeroness of the remainder is part of the second alternative.

**Definition 1.2 (Max inequality).**

$$\operatorname{MaxInequality}\left(f\right) \iff \forall (a: \operatorname{Nonzero}\left(R\right)) (b: \operatorname{Nonzero}\left(R\right)), a + b \neq 0 \to \operatorname{f}\left(a + b\right)\le\operatorname{max}\left(\operatorname{f}\left(a\right), \operatorname{f}\left(b\right)\right)$$

*Formalization.* `D5/S0/Certificates/Algebra/SekhonUltraEuclideanRefutation.MaxInequality` (`✓ std3`).

*Citation.* Senan Sekhon (2026). *A Necessary and Sufficient Condition for Uniqueness of Euclidean Division*. DOI: [10.48550/arXiv.2604.24399](https://doi.org/10.48550/arXiv.2604.24399). URL: <https://arxiv.org/abs/2604.24399v2>.

*Commentary.*

Definition 2.8, printed p. 3. The nonzero sum is supplied with its proof of nonzeroness. UltraEuclidean is the conjunction of Euclidean and MaxInequality on the same function.

**Definition 1.3 (Attained minimum over nonzero multiples).**

$$\operatorname{refinement}\left(f, a\right) = \operatorname{min}_{c \in \operatorname{Nonzero}\left(R\right)} \operatorname{f}\left(a \times c\right)$$

*Formalization.* `D5/S0/Certificates/Algebra/SekhonUltraEuclideanRefutation.refinement` (`✓ std3`).

*Citation.* Senan Sekhon (2026). *A Necessary and Sufficient Condition for Uniqueness of Euclidean Division*. DOI: [10.48550/arXiv.2604.24399](https://doi.org/10.48550/arXiv.2604.24399). URL: <https://arxiv.org/abs/2604.24399v2>.

*Commentary.*

Definition 2.5, printed p. 3. R is an integral domain and f is a natural-valued function on its nonzero subtype. The product of two nonzero elements is nonzero. Nat.find takes the least attained value over all nonzero multipliers; one supplies existence.

**Theorem 1.4 (Exact least support window).**

$$\forall (p: \operatorname{Nonzero}\left(\operatorname{Laurent}\right)), \operatorname{IsLeast}\left(\{(n: \mathbb{N}) \mid \operatorname{InWindow}\left(p, n\right)\}, \operatorname{windowValue}\left(p\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Algebra/SekhonUltraEuclideanRefutation.windowValue_isLeast` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Senan Sekhon (2026). *A Necessary and Sufficient Condition for Uniqueness of Euclidean Division*. DOI: [10.48550/arXiv.2604.24399](https://doi.org/10.48550/arXiv.2604.24399). URL: <https://arxiv.org/abs/2604.24399v2>.

*Commentary.*

Laurent is the Mathlib LaurentPolynomial over ZMod 2. InWindow means that every support exponent lies between lower n = −floor(n/2) and upper n = ceil(n/2), inclusive. windowValue is the least such width. Finite support gives existence and the theorem gives membership and a lower bound against every eligible width.

**Definition 1.5 (Section 5 conjecture).**

$$\forall (R: \operatorname{Type} 0) [\operatorname{CommRing}\left(R\right)] [\operatorname{IsDomain}\left(R\right)] (f: \operatorname{Nonzero}\left(R\right) \to \mathbb{N}), \operatorname{UltraEuclidean}\left(f\right) \to \operatorname{UltraEuclidean}\left(\operatorname{refinement}\left(f\right)\right)$$

*Formalization.* `D5/S0/Certificates/Algebra/SekhonUltraEuclideanRefutation.claim` (`✓ std3`).

*Citation.* Senan Sekhon (2026). *A Necessary and Sufficient Condition for Uniqueness of Euclidean Division*. DOI: [10.48550/arXiv.2604.24399](https://doi.org/10.48550/arXiv.2604.24399). URL: <https://arxiv.org/abs/2604.24399v2>.

*Commentary.*

Sekhon, arXiv:2604.24399v2, §5, printed p. 6. The integral domain and all natural-valued functions on its nonzero subtype are universally quantified. The ordinary Type 0 includes the infinite Laurent domain used in the refutation.

**Theorem 1.6 (Refutation of preservation under refinement).**

$$\neg (\forall (R: \operatorname{Type} 0) [\operatorname{CommRing}\left(R\right)] [\operatorname{IsDomain}\left(R\right)] (f: \operatorname{Nonzero}\left(R\right) \to \mathbb{N}), \operatorname{UltraEuclidean}\left(f\right) \to \operatorname{UltraEuclidean}\left(\operatorname{refinement}\left(f\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Algebra/SekhonUltraEuclideanRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/sekhon-2026-ultra-euclidean-refinement` (refuted) by `D5/S0/Certificates/Algebra/SekhonUltraEuclideanRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"sekhon-2026-ultra-euclidean-refinement","declaration_gid":"D5/S0/Certificates/Algebra/SekhonUltraEuclideanRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Senan Sekhon (2026). *A Necessary and Sufficient Condition for Uniqueness of Euclidean Division*. DOI: [10.48550/arXiv.2604.24399](https://doi.org/10.48550/arXiv.2604.24399). URL: <https://arxiv.org/abs/2604.24399v2>.

*Commentary.*

Take R = F₂[t,t⁻¹]. The nested centered support windows establish the original max inequality for all eligible pairs. For any nonzero divisor b, translating its least exponent to zero produces a monic polynomial g with constant term one and degree d at most windowValue(b). In the quotient by b, the identity g = 1 + t·g.divX makes −g.divX a representative of t⁻¹. Every Laurent class therefore has an ordinary polynomial representative.

For an arbitrary dividend a, represent t⁻ᴸa by an ordinary polynomial with L = lower(d−1), taking natural subtraction. Divide by g and shift the remainder back by tᴸ. A unit divisor gives zero remainder. A nonzero remainder fits the centered window of width d−1, so its window value is strictly below that of b. The quotient equality gives an actual q with a = qb + r.

Multipliers one and t⁻¹ give refined values zero on one and t. The only nonzero polynomial of window value zero is one. Evaluation at t = 1 sends every multiple of 1+t to zero, while its original window value is one. Its refined value is therefore one. The resulting 1 ≤ max(0,0) is false. Proposition 2.6 of the source remains applicable, giving strong Euclideanity of the refinement.

## References

- Truth anchor: `D5/S0/Certificates/Algebra/SekhonUltraEuclideanRefutation.Euclidean`
- Truth anchor: `D5/S0/Certificates/Algebra/SekhonUltraEuclideanRefutation.MaxInequality`
- Truth anchor: `D5/S0/Certificates/Algebra/SekhonUltraEuclideanRefutation.claim`
- Truth anchor: `D5/S0/Certificates/Algebra/SekhonUltraEuclideanRefutation.refinement`
- Truth anchor: `D5/S0/Certificates/Algebra/SekhonUltraEuclideanRefutation.result`
- Truth anchor: `D5/S0/Certificates/Algebra/SekhonUltraEuclideanRefutation.windowValue_isLeast`
