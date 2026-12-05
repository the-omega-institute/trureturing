# Prescribed-size product packings in finite groups

## Abstract

The exact constants for injective multiplication on two arbitrary subsets of any finite group.

Open Problem 6 in Section 5, page 20 of arXiv:2512.17110v1 gives the representation-count condition for subsets of a finite group. Here S and T are arbitrary subsets and may contain the identity. Section 2 states a standing inverse-closure convention for S, T and U. The inverse-closed interpretation and the identity-free asymptotic question in Problem 7 lie outside the statements below.

Write n for the order of G and N(S,T,z) for the cardinality of the set of ordered pairs (s,t) in S × T with st = z. The condition on N is equivalent to injectivity of multiplication on that Cartesian product. G ranges over all finite groups, including the trivial group, and a and b range over positive integers.

**Theorem 1.1 (Sharp range for the arbitrary-subset display).**

$$\forall c \in \mathbb{R}, (0 < c \land (\forall G, \forall a,b \in \mathbb{N}, 0 < a \implies 0 < b \implies ab \leq c\sqrt{n} \implies \exists S,T \in \mathcal{P}\left(G\right), \lvert S\rvert = a \land \lvert T\rvert = b \land \forall z \in G, N\left(S, T, z\right) \leq 1)) \iff (0 < c \land c < 2)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/AdjacencyProduct/HermanMiraftabPacking.admissible_iff` (`✓ std3`). ∎

*Resolves.* `Problems/herman-miraftab-2025-problem-6-arbitrary-subsets` (proved) by `D5/S3/Combinatorics/Graph/AdjacencyProduct/HermanMiraftabPacking.admissible_iff`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"herman-miraftab-2025-problem-6-arbitrary-subsets","declaration_gid":"D5/S3/Combinatorics/Graph/AdjacencyProduct/HermanMiraftabPacking.admissible_iff","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Allen W. Herman and Bobby Miraftab (2025). *On Matrix Product Factorization of Cayley graphs*. DOI: [10.48550/arXiv.2512.17110](https://doi.org/10.48550/arXiv.2512.17110). URL: <https://arxiv.org/abs/2512.17110v1>.

*Commentary.*

For c < 2, the bound ab ≤ c√n implies ab < 2√n ≤ n + 1. Since ab is an integer, ab ≤ n, and both sizes are individually feasible. The bounded-size theorem applies because 2 < 4/√3.

At c = 2, the trivial group and sizes (1,2) satisfy the product bound, but a two-element subset cannot exist. The same obstruction works for every larger c. The admissible constants have supremum 2 and no maximum.

**Theorem 1.2 (Sharp range with feasible sizes).**

$$\forall c \in \mathbb{R}, (0 < c \land (\forall G, \forall a,b \in \mathbb{N}, 0 < a \implies 0 < b \implies a \leq n \implies b \leq n \implies ab \leq c\sqrt{n} \implies \exists S,T \in \mathcal{P}\left(G\right), \lvert S\rvert = a \land \lvert T\rvert = b \land \forall z \in G, N\left(S, T, z\right) \leq 1)) \iff (0 < c \land c < \frac{4}{\sqrt{3}})$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/AdjacencyProduct/HermanMiraftabPacking.admissibleBounded_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Allen W. Herman and Bobby Miraftab (2025). *On Matrix Product Factorization of Cayley graphs*. DOI: [10.48550/arXiv.2512.17110](https://doi.org/10.48550/arXiv.2512.17110). URL: <https://arxiv.org/abs/2512.17110v1>.

*Commentary.*

Fix a nonempty set A of size a and choose an inclusion-maximal disjoint family of right translates Aβ with β in B. Every Ax intersects one of these translates, so G = (A⁻¹A)B. All diagonal inverse products give the identity, and the off-diagonal pairs contribute at most a(a − 1) elements. Thus n ≤ (a(a − 1) + 1)|B|, and any b translates suffice when n > (b − 1)(a(a − 1) + 1). The covering argument is classical. See Tao, Lemma 3.6, Rodgers and Sahay, Lemma 5, and Hooshmand and Kabenyuk, Section 2.1.

A singleton factor can be the identity. Inversion swaps the order and the prescribed sizes by sending (S,T) to (T⁻¹,S⁻¹). For 2 ≤ a ≤ b the integer estimate 16(b − 1)(a(a − 1) + 1) ≤ 3a²b² gives the packing threshold because ab < (4/√3)√n.

The cyclic group of order three with a = b = 2 meets the size bounds and the product bound at c = 4/√3. Its four ordered pairs cannot inject into a group of order three. The same obstruction works for every larger c, so the supremum is 4/√3 and there is no maximum.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/AdjacencyProduct/HermanMiraftabPacking.admissibleBounded_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/AdjacencyProduct/HermanMiraftabPacking.admissible_iff`
