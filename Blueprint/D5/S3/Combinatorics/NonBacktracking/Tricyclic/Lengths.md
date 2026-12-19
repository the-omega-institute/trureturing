# Normalization of parallel lengths

## Abstract

Simplicity imposes positive lengths, loops of length at least three, and at most one unit edge in each nonloop parallel class.

**Definition 1.1 (Simple subdivision constraints).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Lengths.AdmissibleLengths`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Lengths.AdmissibleLengths` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The positive lengths satisfy the loop and parallel-class requirements.

**Theorem 1.2 (Base lengths imply admissibility).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Lengths.admissible_of_base_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Lengths.admissible_of_base_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Every tuple above its row base satisfies these constraints.

**Theorem 1.3 (Parallel-edge normalization).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Lengths.normalize_lengths`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Lengths.normalize_lengths` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Permuting only same-endpoint edges gives a tuple above the base and preserves both the total and the homogeneous numerator.

## References

- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Lengths.AdmissibleLengths`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Lengths.admissible_of_base_le`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Lengths.normalize_lengths`
- Dependency: [D5/S3/Combinatorics/NonBacktracking/Tricyclic/Nonhub](Nonhub.md)
