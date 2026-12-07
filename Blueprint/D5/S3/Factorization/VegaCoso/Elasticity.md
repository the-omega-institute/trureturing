# Unbounded elasticity in the one-fixed-point monoid

## Abstract

For every real bound one element has an atomic factorization of length two and another of length greater than twice the bound.

**Theorem 1.1 (Unbounded elasticity in the one-fixed-point monoid).**

$$\begin{aligned}\forall R: \mathbb{R}, \exists p: M, \exists s, l: \operatorname{List}(M),\\(\forall a \in s, \operatorname{Irreducible}(a)) \land (\forall a \in l, \operatorname{Irreducible}(a)) \land\\\operatorname{prod}(s) = p \land \operatorname{prod}(l) = p \land\\\operatorname{length}(s) = 2 \land 2 \cdot R < (\operatorname{length}(l): \mathbb{R})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/VegaCoso/Elasticity.two_atomic_factorizations_real` (`✓ std3`). ∎

*Resolves.* `Problems/vega-coso-2026-fixed-one-elasticity` (proved) by `D5/S3/Factorization/VegaCoso/Elasticity.two_atomic_factorizations_real`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"vega-coso-2026-fixed-one-elasticity","declaration_gid":"D5/S3/Factorization/VegaCoso/Elasticity.two_atomic_factorizations_real","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Juan Antonio Vega Coso (2026). *The semiring of spectral duality skeletons: cancellation, characters and factorization*. DOI: [10.48550/arXiv.2610.23684](https://doi.org/10.48550/arXiv.2610.23684). URL: <https://arxiv.org/abs/2610.23684v2>.

*Commentary.*

M denotes FixedOne, the monoid of symmetric finite formal real-exponent sums with natural coefficients and odd augmentation. For even n ≥ 2, set B = n(X + X⁻¹) + n² + 1, V = X + X⁻¹ − 1, T = 1 + X + X⁻¹ and U = 1 + X² + X⁻². Use the least k for which BᵏV is coefficientwise nonnegative. Then (BᵏV)T = BᵏU, with all listed factors irreducible in M. Both factorizations have the same product. Proposition 4.21 transports these factorizations to the reduced skeleton monoid, answering Section 7 item 3.

## References

- Truth anchor: `D5/S3/Factorization/VegaCoso/Elasticity.two_atomic_factorizations_real`
- Dependency: [D5/S3/Factorization/VegaCoso/Monoid](Monoid.md)
