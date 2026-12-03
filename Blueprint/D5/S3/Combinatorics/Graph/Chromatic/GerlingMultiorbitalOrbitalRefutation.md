# The multiorbital polynomial does not determine the orbital polynomial

## Abstract

Faithful C20 actions on a 56-vertex star have equal multiorbital and unequal orbital polynomials.

**Definition 1.1 (Gerling’s converse).**

$$\forall G \in FiniteGroup, n \in \mathbb{N}, m \in \mathbb{N}, A \in \operatorname{GraphAction}\left(G, n\right), B \in \operatorname{GraphAction}\left(G, m\right),\; \operatorname{Faithful}\left(A\right) \Rightarrow \left(\operatorname{Faithful}\left(B\right) \Rightarrow \left(\operatorname{multiorbital}\left(A\right) = \operatorname{multiorbital}\left(B\right) \Rightarrow \operatorname{orbital}\left(A\right) = \operatorname{orbital}\left(B\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Chromatic/GerlingMultiorbitalOrbitalRefutation.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Melanie Gerling (2026). *The Multiorbital Bivariate Chromatic Polynomial: A Subgroup-Lattice Refinement*. URL: <https://arxiv.org/html/2609.01866v5>.

*Commentary.*

The finite group G is common to the two actions. For any natural numbers n and m, the inputs are finite simple graphs with vertex sets Fin n and Fin m, together with homomorphisms from G to their adjacency-preserving permutations. Faithfulness means that each homomorphism is injective. Both invariant equalities are in the rational polynomial ring in x and y.

Definition 3.8 averages the cycle-quotient polynomials over the elements of each subgroup. The orbital polynomial uses the full group. The multiorbital polynomial sums the subgroup averages, including those of the trivial subgroup and the full group.

**Theorem 1.2 (Two faithful actions on a 56-vertex star).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chromatic/GerlingMultiorbitalOrbitalRefutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Melanie Gerling (2026). *The Multiorbital Bivariate Chromatic Polynomial: A Subgroup-Lattice Refinement*. URL: <https://arxiv.org/html/2609.01866v5>.

*Commentary.*

For both actions the star has one fixed center and 55 leaves. A generator rotates disjoint leaf blocks of sizes 1, 2, 4, 5, 10 and 20. The first action has multiplicities (6, 2, 5, 3, 1, 0), and the second has (0, 15, 0, 1, 0, 1). Both permutations have order 20. The generator has seven fixed vertices in the first action and one in the second, so the actions admit no equivariant graph isomorphism.

At element orders 1, 2, 4, 5, 10 and 20, the two leaf-cycle counts are (55, 45, 33, 35, 25, 17) and (55, 45, 25, 35, 33, 17). Each quotient is a loopless star with one leaf per leaf cycle. If there are m leaf cycles, the polynomial is (x − y)x^m + y(x − 1)^m. A center colored outside the proper palette leaves x choices at each leaf. A proper center color leaves x − 1. Equality at all integer palettes with 0 ≤ y ≤ x determines the bivariate polynomial.

There is one subgroup of each order dividing 20. When all subgroup averages are added, the total weights at element orders 1, 2, 4, 5, 10 and 20 are (21/10, 9/10, 3/5, 7/5, 3/5, 2/5). The equal weights at orders 4 and 10 make the two multiorbital polynomials identical. In the orbital average their weights are 1/10 and 1/5. At x = 2 and y = 0 the first orbital polynomial minus the second is −1,711,276,032.

The result concerns the single multiorbital polynomial at G. The full subgroup-indexed family determines the orbital polynomials by Möbius inversion.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/GerlingMultiorbitalOrbitalRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/GerlingMultiorbitalOrbitalRefutation.result`
- Dependency: [D5/S3/Combinatorics/Graph/Chromatic/GerlingMultiorbitalCompletenessRefutation](GerlingMultiorbitalCompletenessRefutation.md)
