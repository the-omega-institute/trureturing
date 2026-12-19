# Relabeling core darts

## Abstract

An occurrence-preserving edge bijection and vertex permutation preserve the row transition when each orientation is flipped if its endpoints were sorted in reverse order.

**Definition 1.1 (Dart transport).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreRelabel.coreDartRelabel`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreRelabel.coreDartRelabel` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Extend the edge-index equivalence to both orientations with the required sorting flip.

**Theorem 1.2 (Tail transport).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreRelabel.coreDartRelabel_tail`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreRelabel.coreDartRelabel_tail` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The relabeled tail is the image of the original tail.

**Theorem 1.3 (Reversal transport).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreRelabel.coreDartRelabel_reverse`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreRelabel.coreDartRelabel_reverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The dart equivalence commutes with reversal.

**Theorem 1.4 (Incidence transport).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreRelabel.coreDartRelabel_degree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreRelabel.coreDartRelabel_degree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The indexed incidence count at a relabeled vertex equals its original degree.

**Theorem 1.5 (Transition transport).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreRelabel.coreDartRelabel_transition`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreRelabel.coreDartRelabel_transition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Exact transition weights agree in the relabeled dart coordinates.

## References

- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreRelabel.coreDartRelabel`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreRelabel.coreDartRelabel_degree`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreRelabel.coreDartRelabel_reverse`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreRelabel.coreDartRelabel_tail`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreRelabel.coreDartRelabel_transition`
- Dependency: [D5/S3/Combinatorics/NonBacktracking/Tricyclic/Classification](Classification.md)
- Dependency: [D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport](CoreSupport.md)
