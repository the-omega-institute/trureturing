# Ma's seven-element distinct-powers question

## Abstract

Every seven-element subset of a finite group with no elements of orders 2 through 8 admits pairwise distinct powers with exponents 1 through 7.

**Theorem 1.1 (The unrestricted seven-element case in Section 9).**

$$\forall (G : Type) [Group\left(G\right)] [Finite\left(G\right)] (A : Finset\left(G\right)), A.card = 7 \to (\forall (x : G) (k : \mathbb{N}), 2 \le k \to k \le 8 \to orderOf\left(x\right) \neq k) \to \exists (a : Fin\left(7\right) \equiv \{x : G \mid x \in A\}), \forall (i j : Fin\left(7\right)), (a\left(i\right) : G)^{i.val + 1} = (a\left(j\right) : G)^{j.val + 1} \to i = j$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven.result` (`✓ std3`). ∎

*Resolves.* `Problems/ma-2026-distinct-powers-seven` (proved) by `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"ma-2026-distinct-powers-seven","declaration_gid":"D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Dingying Ma (2026). *On Distinct Powers in Finite Groups*. DOI: [10.48550/arXiv.2611.13582](https://doi.org/10.48550/arXiv.2611.13582). URL: <https://arxiv.org/abs/2611.13582v1>.

*Commentary.*

Dingying Ma asks this question in Section 9, p. 16 of arXiv:2611.13582v1. The group is arbitrary and finite. The excluded orders apply to every group element. The equivalence lists every element of the subset once, and the exponent at index i is i + 1.

Each allowed power preserves the generated cyclic subgroup. The size-four theorem covers all partitions with class sizes at most four. A class of size five uses exponents 3 through 7. The remaining elements use 1 and 2, with the endpoint-pair result if they belong to the same generator class.

A class of size six uses exponents 1, 3, 4, 5, 6, 7 below full order 49 and exponents 2 through 7 at full order at least 49. A class of size seven uses all seven exponents. The small-order arrangements use a Vandermonde identity. At large orders, collision counting and multiplier bounds show that fewer than all permutations collide.

## References

- Truth anchor: `D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven.result`
- Dependency: [D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersFour](MaDistinctPowersFour.md)
- Dependency: [D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersFour/LocalPowers](MaDistinctPowersFour/LocalPowers.md)
- Dependency: [D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/SevenCollision](MaDistinctPowersSeven/SevenCollision.md)
