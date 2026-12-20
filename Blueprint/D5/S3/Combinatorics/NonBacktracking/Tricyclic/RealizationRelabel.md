# Isomorphisms of subdivisions

## Abstract

A vertex and edge relabeling preserving lengths and unordered endpoints acts on disjoint interior coordinates by the identity or reversal of positions.

**Definition 1.1 (Subdivision graph isomorphism).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/RealizationRelabel.realizationIso`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/Tricyclic/RealizationRelabel.realizationIso` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The explicit coordinate equivalence preserves adjacency in both directions under endpoint and length transport.

**Theorem 1.2 (Relabeled length admissibility).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/RealizationRelabel.relabel_admissible`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/RealizationRelabel.relabel_admissible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

An endpoint-preserving permutation preserves the simplicity constraints.

**Definition 1.3 (Parallel-edge isomorphism).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/RealizationRelabel.parallelRealizationIso`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/Tricyclic/RealizationRelabel.parallelRealizationIso` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Permuting lengths among parallel edges gives an isomorphic simple subdivision.

**Theorem 1.4 (Normalized realization).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/RealizationRelabel.normalize_realization`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/RealizationRelabel.normalize_realization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The normalization preserves total and numerator and yields an isomorphism of the two actual simple graphs.

## References

- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/RealizationRelabel.normalize_realization`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/RealizationRelabel.parallelRealizationIso`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/RealizationRelabel.realizationIso`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/RealizationRelabel.relabel_admissible`
- Dependency: [D5/S3/Combinatorics/NonBacktracking/Tricyclic/Classification](Classification.md)
- Dependency: [D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization](Realization.md)
