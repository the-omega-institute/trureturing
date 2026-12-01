# The smallest identifying Cayley-table filling at order 25

## Abstract

Three entries are necessary and sufficient to identify a group of order 25.

**Definition 1.1 (Minimum size of an identifying filling).**

$$\forall n \in \mathbb{N},\; a\left(n\right) = sInf\left(\{k \in \mathbb{N} \mid (\exists P \in Filling\left(n\right),\; Identifies\left(P\right) \land size\left(P\right) = k)\}\right)$$

*Formalization.* `D5/S3/FiniteGroups/CayleyTables/ChernevCayleyOrder25.a` (`✓ std3`).

*Citation.* Andrey M. Chernev, Nikolay A. Chernev (2026). *On the Smallest Cayley Table Fill That Uniquely Determines a Group*. DOI: [10.48550/arXiv.2611.25532](https://doi.org/10.48550/arXiv.2611.25532). URL: <https://arxiv.org/abs/2611.25532v1>.

*Commentary.*

A filling is a partial function from ordered pairs of n shared labels to those labels. A group realizes it if some bijection from the labels to the whole group preserves every specified product. The convention prescribes no identity label. An identifying filling has at least one realization and any two realizing groups are isomorphic. The size is the number of specified cells. The displayed infimum is a natural-number minimum when the set is nonempty.

**Theorem 1.2 (Exact value at order 25).**

$$a\left(25\right) = 3$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CayleyTables/ChernevCayleyOrder25.a_order25` (`✓ std3`). ∎

*Resolves.* `Problems/chernev-chernev-2026-cayley-order-25` (proved) by `D5/S3/FiniteGroups/CayleyTables/ChernevCayleyOrder25.a_order25`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"chernev-chernev-2026-cayley-order-25","declaration_gid":"D5/S3/FiniteGroups/CayleyTables/ChernevCayleyOrder25.a_order25","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Andrey M. Chernev, Nikolay A. Chernev (2026). *On the Smallest Cayley Table Fill That Uniquely Determines a Group*. DOI: [10.48550/arXiv.2611.25532](https://doi.org/10.48550/arXiv.2611.25532). URL: <https://arxiv.org/abs/2611.25532v1>.

*Commentary.*

The products 1·1 = 2, 2·2 = 4 and 4·2 = 6 label the exponents 1, 2, 4 and 6 in the cyclic group. In any realization the element with label 6 is the sixth power of the element with label 1. The labels differ, so the fifth power is nonidentity and the element has order 25.

For the lower bound, two cells induce an equality relation on their six slots. The finite table gives each pattern either assignments in both order-25 models or a linear combination forcing a collision. The certificate check proves complete pattern coverage. Partial injective assignments extend to full bijections, so every realizable filling with at most two cells occurs in both nonisomorphic groups.

For every prime p at least five, the same transfer argument excludes identifying fillings of at most two cells at order p squared. For p above five the certificate uses integer assignments of span at most six and preserves distinct labels upon reduction modulo p and p squared.

## References

- Truth anchor: `D5/S3/FiniteGroups/CayleyTables/ChernevCayleyOrder25.a`
- Truth anchor: `D5/S3/FiniteGroups/CayleyTables/ChernevCayleyOrder25.a_order25`
