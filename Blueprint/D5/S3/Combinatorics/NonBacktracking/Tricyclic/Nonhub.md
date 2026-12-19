# Uniform comparison of nonhub cores

## Abstract

The estimate applies to arbitrary nonnegative length excesses above the normalized base, with exact row coefficients.

**Theorem 1.1 (Common homogeneous upper bound).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Nonhub.nonhub_homogeneous`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Nonhub.nonhub_homogeneous` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

For every nonhub row and nonnegative rational lengths y, the quadratic is at most six times the square of their sum.

**Theorem 1.2 (Translated length envelope).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Nonhub.nonhub_translated_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Nonhub.nonhub_translated_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

For integer lengths above the base, expand the quadratic and bound its linear term by the largest row gradient and its quadratic excess by the common homogeneous estimate.

**Theorem 1.3 (Strict large-order gap).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Nonhub.nonhub_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Nonhub.nonhub_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

At total length m≥12, the translated nonhub envelope lies below the hub floor by at least 61/18+(m−12)/6+(m−12)²/9.

## References

- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Nonhub.nonhub_gap`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Nonhub.nonhub_homogeneous`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Nonhub.nonhub_translated_upper`
- Dependency: [D5/S3/Combinatorics/NonBacktracking/Tricyclic/Core](Core.md)
