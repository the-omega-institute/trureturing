# Classifying the actual suppressed graph

## Abstract

For every finite connected simple graph of minimum degree at least two and edge surplus two, core suppression yields an indexed row with the original strand data.

**Theorem 1.1 (Dart coordinate tail).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.tail_dart`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.tail_dart` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The row tail in edge-orientation coordinates is the corresponding endpoint.

**Definition 1.2 (Actual core labeling).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.CoreLabel`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.CoreLabel` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

A branch embedding, edge equivalence and orientation flips identify the actual suppressed core with a row while preserving ordered endpoints.

**Definition 1.3 (Orientation equivalence).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.strands`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.strands` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The row darts biject with the actual oriented strands.

**Theorem 1.4 (Orientation coordinates).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.strands_dart`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.strands_dart` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

A row dart maps to the appropriate strand selected by the matched edge and orientation flip.

**Theorem 1.5 (Tail compatibility).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.tail_strands`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.tail_strands` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The matched strand tail maps to the row tail.

**Theorem 1.6 (Reversal compatibility).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.reverse_strands`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.reverse_strands` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The strand equivalence intertwines the two reversals.

**Theorem 1.7 (Head compatibility).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.head_strands`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.head_strands` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The matched strand head maps to the row head.

**Theorem 1.8 (Actual total).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.total_lengths`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.total_lengths` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The sum of row lengths equals the original edge count.

**Theorem 1.9 (Actual simplicity constraints).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.admissible_lengths`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.admissible_lengths` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The actual row lengths are admissible by the loop and parallel-edge theorems.

**Theorem 1.10 (Classification of an actual core).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.exists_coreLabel`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.exists_coreLabel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The incidence counts and cut theorem satisfy the classification predicate, and the occurrence-equivalence produces an endpoint-preserving labeling.

**Theorem 1.11 (Normalized actual labeling).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.exists_normalized_coreLabel`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.exists_normalized_coreLabel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Compose this labeling with the parallel-edge permutation to get lengths above the base.

**Theorem 1.12 (Core transition compatibility).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.transition_strands`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.transition_strands` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The actual strand transition agrees with the real cast of the row rational transition.

**Theorem 1.13 (Fundamental inverse compatibility).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.fundamental_strands`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.fundamental_strands` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Relabeling the actual fundamental inverse gives the cast of the certified row inverse.

**Theorem 1.14 (Quadratic compatibility).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.edgeQuadratic_strands`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.edgeQuadratic_strands` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The actual core quadratic agrees with the rational length value of its matched row.

**Theorem 1.15 (Original graph metric).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.dartKemeny_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.dartKemeny_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The original dart Kemeny constant plus one half equals the row length value divided by twice the original edge count.

## References

- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.CoreLabel`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.admissible_lengths`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.dartKemeny_eq`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.edgeQuadratic_strands`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.exists_coreLabel`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.exists_normalized_coreLabel`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.fundamental_strands`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.head_strands`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.reverse_strands`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.strands`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.strands_dart`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.tail_dart`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.tail_strands`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.total_lengths`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore.transition_strands`
- Dependency: [D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion](../ExpandedChain/CoreExpansion.md)
- Dependency: [D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedMetric](../ExpandedChain/SuppressedMetric.md)
- Dependency: [D5/S3/Combinatorics/NonBacktracking/Tricyclic/Classification](Classification.md)
- Dependency: [D5/S3/Combinatorics/NonBacktracking/Tricyclic/DartQuadratic](DartQuadratic.md)
- Dependency: [D5/S3/Combinatorics/NonBacktracking/Tricyclic/Lengths](Lengths.md)
