# Haslegrave Question 5.4

## Abstract

Ternary incidence digits bound the exclusive sum number in terms of the sum index.

**Definition 1.1 (Distinct edge sums).**

Lean statement: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveExclusiveSums.edgeSums`

*Formalization.* `D5/S3/Combinatorics/EdgeLabeling/HaslegraveExclusiveSums.edgeSums` (`✓ std3`).

*Citation.* John Haslegrave (2023). *Sum index, difference index and exclusive sum number of graphs*. DOI: [10.1007/s00373-023-02624-0](https://doi.org/10.1007/s00373-023-02624-0). URL: <https://arxiv.org/abs/2104.06959v3>.

*Commentary.*

Take the image of the ordered adjacent vertex pairs under addition of their integer labels. Reversing the endpoints gives the same sum.

**Definition 1.2 (Sum index).**

Lean statement: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveExclusiveSums.sumIndex`

*Formalization.* `D5/S3/Combinatorics/EdgeLabeling/HaslegraveExclusiveSums.sumIndex` (`✓ std3`).

*Citation.* John Haslegrave (2023). *Sum index, difference index and exclusive sum number of graphs*. DOI: [10.1007/s00373-023-02624-0](https://doi.org/10.1007/s00373-023-02624-0). URL: <https://arxiv.org/abs/2104.06959v3>.

*Commentary.*

The least attained cardinality of the distinct edge sums over all injective integer vertex labellings.

**Definition 1.3 (Exclusive sum labelling).**

Lean statement: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveExclusiveSums.ExclusiveLabelling`

*Formalization.* `D5/S3/Combinatorics/EdgeLabeling/HaslegraveExclusiveSums.ExclusiveLabelling` (`✓ std3`).

*Citation.* John Haslegrave (2023). *Sum index, difference index and exclusive sum number of graphs*. DOI: [10.1007/s00373-023-02624-0](https://doi.org/10.1007/s00373-023-02624-0). URL: <https://arxiv.org/abs/2104.06959v3>.

*Commentary.*

Adjoin r isolated vertices by taking the disjoint graph sum with the edgeless graph on Fin r. Use distinct positive integer labels. A pair of distinct augmented vertices is adjacent exactly when its label sum is an augmented vertex label. Only added vertices may carry edge-sum labels. The interval construction makes every added vertex working.

**Definition 1.4 (Exclusive sum number).**

Lean statement: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveExclusiveSums.exclusiveSumNumber`

*Formalization.* `D5/S3/Combinatorics/EdgeLabeling/HaslegraveExclusiveSums.exclusiveSumNumber` (`✓ std3`).

*Citation.* John Haslegrave (2023). *Sum index, difference index and exclusive sum number of graphs*. DOI: [10.1007/s00373-023-02624-0](https://doi.org/10.1007/s00373-023-02624-0). URL: <https://arxiv.org/abs/2104.06959v3>.

*Commentary.*

The least r admitting an exclusive sum labelling of the augmented graph.

**Definition 1.5 (Positive two-set representation).**

Lean statement: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveExclusiveSums.PositiveRepresentation`

*Formalization.* `D5/S3/Combinatorics/EdgeLabeling/HaslegraveExclusiveSums.PositiveRepresentation` (`✓ std3`).

*Citation.* John Haslegrave (2023). *Sum index, difference index and exclusive sum number of graphs*. DOI: [10.1007/s00373-023-02624-0](https://doi.org/10.1007/s00373-023-02624-0). URL: <https://arxiv.org/abs/2104.06959v3>.

*Commentary.*

An injective positive integer labelling identifies the vertices with its image S. A distinct pair is adjacent exactly when its sum belongs to a finite positive set T.

**Definition 1.6 (Minimum size of the second set).**

Lean statement: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveExclusiveSums.twoSetMinimum`

*Formalization.* `D5/S3/Combinatorics/EdgeLabeling/HaslegraveExclusiveSums.twoSetMinimum` (`✓ std3`).

*Citation.* John Haslegrave (2023). *Sum index, difference index and exclusive sum number of graphs*. DOI: [10.1007/s00373-023-02624-0](https://doi.org/10.1007/s00373-023-02624-0). URL: <https://arxiv.org/abs/2104.06959v3>.

*Commentary.*

Proposition 1.3 identifies the least attainable size of T with the exclusive sum number. Disjointness of S and T alone is insufficient for the printed converse. For instance, S = {1, 2, 4} and T = {3} admit an unintended edge from 1 to 3 if all labels are assigned directly. Discard unused elements of T. Translate the original labels into [L, L + D] and the edge sums by twice the same shift. With L > 2D, each old-old sum exceeds all old labels and every sum involving an added vertex exceeds all labels. Every added vertex represents an actual edge sum.

**Definition 1.7 (The uniform existential in Question 5.4).**

$$claim \Leftrightarrow \left(\exists K \in \mathbb{N},\; \forall N \in \mathbb{N},\; \exists n \in \mathbb{N},\; \exists G \in \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{sumIndex}\left(G\right) \le K \land N < \operatorname{exclusiveSumNumber}\left(G\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/EdgeLabeling/HaslegraveExclusiveSums.claim` (`✓ std3`).

*Citation.* John Haslegrave (2023). *Sum index, difference index and exclusive sum number of graphs*. DOI: [10.1007/s00373-023-02624-0](https://doi.org/10.1007/s00373-023-02624-0). URL: <https://arxiv.org/abs/2104.06959v3>.

*Commentary.*

K bounds the sum index independently of the order n and of the threshold N. G ranges over all simple graphs on Fin n, including the empty graph and graphs with isolated vertices. Finite vertex sets can be relabelled by Fin n.

**Theorem 1.8 (The exclusive sum number is bounded at bounded sum index).**

$$\neg \left(\exists K \in \mathbb{N},\; \forall N \in \mathbb{N},\; \exists n \in \mathbb{N},\; \exists G \in \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{sumIndex}\left(G\right) \le K \land N < \operatorname{exclusiveSumNumber}\left(G\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/HaslegraveExclusiveSums.result` (`✓ std3`). ∎

*Resolves.* `Problems/haslegrave-exclusive-sum-bounded-sum-index` (refuted) by `D5/S3/Combinatorics/EdgeLabeling/HaslegraveExclusiveSums.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"haslegrave-exclusive-sum-bounded-sum-index","declaration_gid":"D5/S3/Combinatorics/EdgeLabeling/HaslegraveExclusiveSums.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* John Haslegrave (2023). *Sum index, difference index and exclusive sum number of graphs*. DOI: [10.1007/s00373-023-02624-0](https://doi.org/10.1007/s00373-023-02624-0). URL: <https://arxiv.org/abs/2104.06959v3>.

*Acknowledgement.* Joshua Harrington; Eugene Henninger-Voss; Kedar Karhadkar; Emily Robinson; Tony W. H. Wong (2022). *Sum Index and Difference Index of Graphs*. DOI: [10.1016/j.dam.2022.10.020](https://doi.org/10.1016/j.dam.2022.10.020). URL: <https://arxiv.org/abs/2008.09265v2>.

*Commentary.*

Start with an injective labelling attaining sum index k. Append one ternary incidence digit per edge-sum value to each label, keeping the original label in the high block. A collision with an edge sum forces agreement of the original sum and all ternary digits. The digit for that edge's original sum is two, hence both vertices have the incidence bit. Integer cancellation and injectivity make the partner unique, as in the matching-colour argument of Harrington et al., Theorem 2.1. The matching digit is fixed, so each of the k colours gives at most 3 to the power (k - 1) refined sums. Interval translation produces positive exclusive labels. Edgeless graphs use zero added vertices. Taking N = K times 3 to the power (K - 1) contradicts the asserted strict excess for every natural K.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveExclusiveSums.ExclusiveLabelling`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveExclusiveSums.PositiveRepresentation`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveExclusiveSums.claim`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveExclusiveSums.edgeSums`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveExclusiveSums.exclusiveSumNumber`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveExclusiveSums.result`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveExclusiveSums.sumIndex`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveExclusiveSums.twoSetMinimum`
