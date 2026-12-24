# Generating magic maps on distance magic graphs

## Abstract

A twelve-vertex distance magic graph refutes Batal's Conjecture 4.4.

**Definition 1.1 (Conjecture 4.4).**

Lean statement: `D5/S3/Combinatorics/Graph/DistanceMagic/BatalGeneratingMagicRefutation.claim`

*Formalization.* `D5/S3/Combinatorics/Graph/DistanceMagic/BatalGeneratingMagicRefutation.claim` (`✓ std3`).

*Citation.* Ahmet Batal (2026). *Algebraic characterizations of generating and affinely generating Γ-magic maps and Γ-distance magic labelings on regular graphs*. DOI: [10.48550/arXiv.2609.05934](https://doi.org/10.48550/arXiv.2609.05934). URL: <https://arxiv.org/abs/2609.05934v1>.

*Commentary.*

The conjecture ranges over all finite simple graphs with an ordinary distance magic labeling. Such a labeling bijects the vertices with the integers from 1 to the graph order and has constant integer sums over open neighborhoods.

For every finite abelian group of the same order, the conjecture asks for a map with constant group-valued open-neighborhood sums whose image generates the group. The map may use zero and repeat labels.

**Theorem 1.2 (A twelve-vertex counterexample).**

Lean statement: `D5/S3/Combinatorics/Graph/DistanceMagic/BatalGeneratingMagicRefutation.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DistanceMagic/BatalGeneratingMagicRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/batal-2026-generating-distance-magic` (refuted) by `D5/S3/Combinatorics/Graph/DistanceMagic/BatalGeneratingMagicRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"batal-2026-generating-distance-magic","declaration_gid":"D5/S3/Combinatorics/Graph/DistanceMagic/BatalGeneratingMagicRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Ahmet Batal (2026). *Algebraic characterizations of generating and affinely generating Γ-magic maps and Γ-distance magic labelings on regular graphs*. DOI: [10.48550/arXiv.2609.05934](https://doi.org/10.48550/arXiv.2609.05934). URL: <https://arxiv.org/abs/2609.05934v1>.

*Commentary.*

Label vertex i by i. The twelve open-neighborhood sums are all 25. Use the group ℤ/2ℤ × ℤ/2ℤ × ℤ/3ℤ of order 12.

Over the binary field the adjacency matrix has a checked left inverse and sends the parity vector of the ordinary labels to the all-ones vector. In each binary coordinate of a magic map, the left inverse forces the label vector to be the corresponding coordinate of the magic constant times the parity vector.

The projected labels are zero on even vertices and equal to the projected magic constant on odd vertices. They lie in a subgroup of order at most two in the order-four quotient. A surjective group projection sends a generating set to a generating set, so the original labels cannot generate the order-twelve group. Lean certifies the obstruction using a nonzero binary functional that annihilates the projected constant and all projected labels.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/DistanceMagic/BatalGeneratingMagicRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/DistanceMagic/BatalGeneratingMagicRefutation.result`
