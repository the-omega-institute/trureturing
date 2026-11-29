# Common transversal probability of coprime direct products

## Abstract

The coprime-order assertion in ALM Problem 5.3, formalizing Ma–Zhang's proof.

**Definition 1.1 (The finite-group minimum).**

$$\forall G \in Type,\; [Group\left(G\right)] [Finite\left(G\right)] tp\left(G\right) = \min_{A: Subgroup\left(G\right)} P\left(A\right)$$

*Formalization.* `D5/S3/FiniteGroups/TransversalProbability/CoprimeProduct.tp` (`✓ std3`).

*Citation.* S. Aivazidis; M. Loukaki; T. W. Müller (2023). *On the common transversal probability in finite groups*. DOI: [10.48550/arXiv.2209.00986](https://doi.org/10.48550/arXiv.2209.00986). URL: <https://arxiv.org/abs/2209.00986v2>.

*Commentary.*

For every finite group G, tp G is the minimum of P over the finite nonempty set of all subgroups of G, including the trivial subgroup and G itself. The implementation uses Finset.univ.inf' with the original specified-subgroup probability TransversalProbabilityMonotone.P. Its numerator counts actual common transversal subsets and its denominator is the subgroup order raised to its index.

**Definition 1.2 (The coprime-order clause).**

$$claim = \left(\forall G \in Type,\; \forall K \in Type,\; [Group\left(G\right)] [Finite\left(G\right)] [Group\left(K\right)] [Finite\left(K\right)] Coprime\left(NatCard\left(G\right), NatCard\left(K\right)\right) \Rightarrow tp\left(G \times K\right) = min\left(tp\left(G\right)^{NatCard\left(K\right)}, tp\left(K\right)^{NatCard\left(G\right)}\right)\right)$$

*Formalization.* `D5/S3/FiniteGroups/TransversalProbability/CoprimeProduct.claim` (`✓ std3`).

*Citation.* S. Aivazidis; M. Loukaki; T. W. Müller (2023). *On the common transversal probability in finite groups*. DOI: [10.48550/arXiv.2209.00986](https://doi.org/10.48550/arXiv.2209.00986). URL: <https://arxiv.org/abs/2209.00986v2>.

*Commentary.*

Problem 5.3, arXiv:2209.00986v2, printed p. 37, asks for equality in (4.13), in particular when the finite group orders are coprime. The displayed proposition retains every such pair of actual finite groups, including groups of order one. NatCard denotes Nat.card, and Coprime denotes Nat.Coprime. The general equality classification remains open here.

**Theorem 1.3 (The exact product equality).**

$$\forall G \in Type,\; \forall K \in Type,\; [Group\left(G\right)] [Finite\left(G\right)] [Group\left(K\right)] [Finite\left(K\right)] Coprime\left(NatCard\left(G\right), NatCard\left(K\right)\right) \Rightarrow tp\left(G \times K\right) = min\left(tp\left(G\right)^{NatCard\left(K\right)}, tp\left(K\right)^{NatCard\left(G\right)}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/TransversalProbability/CoprimeProduct.result` (`✓ std3`). ∎

*Resolves.* `Problems/alm2024-coprime-transversal-probability` (proved) by `D5/S3/FiniteGroups/TransversalProbability/CoprimeProduct.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"alm2024-coprime-transversal-probability","declaration_gid":"D5/S3/FiniteGroups/TransversalProbability/CoprimeProduct.result","resolution_kind":"proved"} -->

*Citation.* S. Aivazidis; M. Loukaki; T. W. Müller (2023). *On the common transversal probability in finite groups*. DOI: [10.48550/arXiv.2209.00986](https://doi.org/10.48550/arXiv.2209.00986). URL: <https://arxiv.org/abs/2209.00986v2>.

*Commentary.*

The proof is due to Haobo Ma and Wenlin Zhang, research note Normal-extension monotonicity: Problem 5.2 of Aivazidis, Loukaki and Müller, Section 4, Corollary 7, source SHA-256 9018aa41822dc655bc91fea965ddbdbd66532ebc217166d7fb5642a9c0361c11. The formalization concerns the existing preregistration #28636.

On an s by t grid, choose independent permutations of the t columns in each row, then independent permutations of the s rows in each column. The second coordinate of the composite recovers every row permutation. Surjectivity of each row permutation then recovers every column permutation. Counting this injection proves (t!)^s (s!)^t ≤ (st)!, which gives orbitWeight(st) ≥ orbitWeight(s)^t orbitWeight(t)^s.

The double coset of a pair for A × B is determined exactly by its two coordinate double cosets. The Mathlib quotient product equivalence restricts to a product of the corresponding left-coset fibres, so the component sizes multiply. The original TransversalProbabilityMonotone.probability_eq_orbit_product and sum_component_size give the literal product formula and the rectangular bound P(A × B) ≥ P(A)^[K:B] P(B)^[G:A].

A trivial subgroup has all component sizes one, with orbitWeight(1)=1. The exact product formula yields P(A × 1)=P(A)^|K| and P(1 × B)=P(B)^|G|. Minimizing subgroups in the two factors give the two upper bounds. For nontrivial A and B, twice each index is at most the corresponding group order. Each probability lies in [0,1]. Both squared factors of the rectangular bound are therefore at least the minimum of the two axis values. Multiplication and order reflection through squaring give the lower bound, using natural exponents throughout. The trivial-coordinate cases use the exact axis identities.

SubgroupConjugacyRatio.subgroupProductEquiv supplies the coprime subgroup splitting, so every subgroup of G × K satisfies the lower bound. Taking the attained minimum yields the displayed equality. The earlier ALM Problem 5.2 normal-extension inequality and Problem 5.6 factorial-product counterexample are available in TransversalProbabilityMonotone and FactorialProductNonunique.

## References

- Truth anchor: `D5/S3/FiniteGroups/TransversalProbability/CoprimeProduct.claim`
- Truth anchor: `D5/S3/FiniteGroups/TransversalProbability/CoprimeProduct.result`
- Truth anchor: `D5/S3/FiniteGroups/TransversalProbability/CoprimeProduct.tp`
- Dependency: [D5/S3/FiniteGroups/SubgroupConjugacyRatio](../SubgroupConjugacyRatio.md)
- Dependency: [D5/S3/FiniteGroups/TransversalProbabilityMonotone](../TransversalProbabilityMonotone.md)
