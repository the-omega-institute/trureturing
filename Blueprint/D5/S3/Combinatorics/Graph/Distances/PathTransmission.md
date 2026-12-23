# The path maximizes every admissible transmission spread

## Abstract

The path maximizes every admissible transmission spread.

**Definition 1.1 (Difference of the transmission tails).**

$$\forall (V: \operatorname{Type}), [\operatorname{Fintype}\left(V\right)] \forall (G: \operatorname{SimpleGraph}\left(V\right)), \forall (k: \mathbb{N}), \operatorname{transmissionSpread}\left(G, k\right) = \operatorname{max}\left(\{0\} \cup \{\sum_{{v \in A}} \operatorname{transmission}\left(G, v\right) - \sum_{{v \in B}} \operatorname{transmission}\left(G, v\right) \mid A,B \in \operatorname{Finset}\left(V\right), \operatorname{card}\left(A\right) = \operatorname{card}\left(B\right) = k\}\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/PathTransmission.transmissionSpread` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the maximum over pairs of vertex selections of size k, with zero as an additional candidate. For 0 < k < the tree order, an antitone ordering realizes it with the two tails.

**Theorem 1.2 (The spread equals the two sorted tails).**

$$\forall (V: \operatorname{Type}), [\operatorname{Fintype}\left(V\right)] \forall (G: \operatorname{SimpleGraph}\left(V\right)), \forall (k: \mathbb{N}), \forall (e: \operatorname{Fin}\left(\operatorname{card}\left(V\right)\right) \equiv V), 0 < k \land k < \operatorname{card}\left(V\right) \land \operatorname{Antitone}\left(\lambda j. \operatorname{transmission}\left(G, e\left(j\right)\right)\right) \implies \operatorname{transmissionSpread}\left(G, k\right) = \sum_{{j < k}} \operatorname{transmission}\left(G, e\left(j\right)\right) - \sum_{{j \geq \operatorname{card}\left(V\right)-k}} \operatorname{transmission}\left(G, e\left(j\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/PathTransmission.transmissionSpread_eq_sortedTails` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The bijection lists every vertex exactly once in nonincreasing transmission order, preserving repeated values. Its first and last k entries attain the maximum, including ties at a boundary.

**Theorem 1.3 (Tamura–Palacios–Petojević Conjecture 7.2).**

$$\forall (V: \operatorname{Type}), [\operatorname{Fintype}\left(V\right)] \forall (G: \operatorname{SimpleGraph}\left(V\right)), \forall (k: \mathbb{N}), \operatorname{IsTree}\left(G\right) \land 1 \leq k \land k \leq \lfloor\frac{\operatorname{card}\left(V\right)}{2}\rfloor \implies \operatorname{transmissionSpread}\left(G, k\right) \leq \operatorname{transmissionSpread}\left(\operatorname{pathGraph}\left(\operatorname{card}\left(V\right)\right), k\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/PathTransmission.tamura_path_maximum` (`✓ std3`). ∎

*Resolves.* `Problems/tamura-palacios-petojevic-conjecture-7-2` (proved) by `D5/S3/Combinatorics/Graph/Distances/PathTransmission.tamura_path_maximum` and `D5/S3/Combinatorics/Graph/Distances/PathTransmission.transmissionSpread_eq_sortedTails`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"tamura-palacios-petojevic-conjecture-7-2","declaration_gid":"D5/S3/Combinatorics/Graph/Distances/PathTransmission.tamura_path_maximum","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"tamura-palacios-petojevic-conjecture-7-2","declaration_gid":"D5/S3/Combinatorics/Graph/Distances/PathTransmission.transmissionSpread_eq_sortedTails","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Shunya Tamura; José Luis Palacios; Aleksandar Petojević (2026). *The Hitting Time Asymmetry Index of Graphs*. DOI: [10.48550/arXiv.2612.03860](https://doi.org/10.48550/arXiv.2612.03860). URL: <https://arxiv.org/abs/2612.03860v1>.

*Commentary.*

For every finite simple tree T of order n and each natural index from one through floor(n/2), the gap between its k largest and k smallest transmissions is bounded by the same gap on the path of order n. The centroid charge bounds the tree gap and cancels exactly on the path, whose tail selections give equality in the bound at the two thresholds.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/PathTransmission.tamura_path_maximum`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/PathTransmission.transmissionSpread`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/PathTransmission.transmissionSpread_eq_sortedTails`
- Dependency: [D5/S3/Combinatorics/Graph/Distances/RootedTransmission](RootedTransmission.md)
