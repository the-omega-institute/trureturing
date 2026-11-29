# Finite-field idempotent counts along powers of two

## Abstract

A characteristic-two refutation of the finite-field idempotent-count distribution consequence of Conjecture 2.

**Definition 1.1 (The finite-field distribution claim).**

$$\operatorname{claim} = (\forall n \in \mathbb{N},\; 0 < n \Rightarrow \left(\forall k \in \mathbb{N},\; \forall e \in \mathbb{R},\; 0 < e \Rightarrow \left(\exists Q \in \mathbb{N},\; \forall p \in \mathbb{N},\; [\operatorname{Fact}\left(\operatorname{Prime}\left(p\right)\right)] \forall r \in \mathbb{N},\; 0 < r \Rightarrow \left(Q \le \operatorname{card}\left(\operatorname{GaloisField}\left(p, r\right)\right) \Rightarrow \left|\operatorname{idempotentMass}\left(n, \operatorname{GaloisField}\left(p, r\right), k\right) - \operatorname{permutationMass}\left(n, k\right)\right| < e\right)\right)\right))$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldDistributionRefutation.claim` (`✓ std3`).

*Citation.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Conjecture 2, page 27, predicts this convergence for fixed positive dimension as the finite-field order grows. The real tolerance is e, and the threshold Q must work for every prime p and positive exponent r. GaloisField(p, r) has cardinality p to the power r and represents the finite field of that order. The mass formulation is the pointwise convergence of the probabilities at every nonnegative integer count.

Remark 23 specifies uniform sampling of invertible structure matrices in a fixed natural basis. The columns of A are the basis squares and span the product space. The nonzero idempotents are precisely the nonzero vectors x whose coordinatewise square, multiplied by A, equals x. The comparison space is the set of all permutations of 2^n minus one letters. Each mass divides the cardinality of the event where the count is k by the cardinality of its sample space.

**Theorem 1.2 (Failure of the distribution claim).**

$$\neg \operatorname{claim}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldDistributionRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/kmv-conjecture-2-finite-field-distribution` (refuted) by `D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldDistributionRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"kmv-conjecture-2-finite-field-distribution","declaration_gid":"D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldDistributionRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Acknowledgement.* Dylan Z. Liu (2026). *Counting perfect evolution algebras over finite fields*. DOI: [10.5281/zenodo.23607776](https://doi.org/10.5281/zenodo.23607776). URL: <https://zenodo.org/records/23607776>.

*Commentary.*

In characteristic two, coordinatewise squaring is additive. So the sum of two distinct nonzero fixed points is a third distinct nonzero fixed point. This is the obstruction behind Liu's Theorem 1.6(c), which shows that the whole idempotent set is a vector space over the two-element field.

At dimension three and count two, the uniform matrix mass is zero at every positive power of two. A five-cycle in the seven-letter permutation space has exactly two fixed letters, so the target mass is positive. Half that mass is a positive tolerance violated at an order exceeding each proposed threshold.

The refutation concerns the fixed-dimension distribution over all sufficiently large prime powers. The generic rational Galois-group assertion, prime-only and odd-characteristic limits, and the separately printed zero-count formula have distinct proof obligations.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldDistributionRefutation.claim`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldDistributionRefutation.result`
