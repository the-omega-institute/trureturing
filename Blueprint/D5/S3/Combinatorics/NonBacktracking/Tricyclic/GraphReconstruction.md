# Reconstruction from the normalized core

## Abstract

Branch and interior coordinates match the original graph with its classified subdivision. The orientation flips determine the reflected internal positions.

**Definition 1.1 (Reconstruct the original graph).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphReconstruction.realizationIso`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphReconstruction.realizationIso` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The actual vertex equivalence identifies both directions of adjacency by matching all original edge slots.

**Theorem 1.2 (Every admissible graph realizes its row).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphReconstruction.exists_normalized_realization`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphReconstruction.exists_normalized_realization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Every finite connected simple tricyclic graph of minimum degree at least two is isomorphic to a normalized listed realization.

## References

- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphReconstruction.exists_normalized_realization`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphReconstruction.realizationIso`
- Dependency: [D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore](GraphCore.md)
- Dependency: [D5/S3/Combinatorics/NonBacktracking/Tricyclic/RealizationRelabel](RealizationRelabel.md)
