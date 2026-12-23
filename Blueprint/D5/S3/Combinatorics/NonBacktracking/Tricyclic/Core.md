# Tricyclic core table and inverse certificates

## Abstract

The fifteen rows encode a connected multigraph core with loops and individually indexed parallel edges. The coefficients have exact rational certificates.

**Theorem 1.1 (Parallel edge swaps preserve the coefficients).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Core.parallel_swap_coefficient`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Core.parallel_swap_coefficient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The row check supplies the coefficient invariance used to preserve the length quadratic when normalizing parallel slots.

**Definition 1.2 (The core rows).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Core.endpoints`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Core.endpoints` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Each array consists of unordered endpoint pairs of the individual edges, in a fixed row order.

**Definition 1.3 (Two darts per core edge).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Core.dartEquiv`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Core.dartEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The doubled index gives a bijection of edges with orientations and the dart index.

**Definition 1.4 (Normalized minimum lengths).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Core.base`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Core.base` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Loops have minimum three, first edges of nonloop parallel classes have minimum one, and later parallel edges have minimum two.

**Definition 1.5 (Homogeneous numerator).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Core.W`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Core.W` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The diagonal and off-diagonal tables define a quadratic in unoriented lengths.

**Theorem 1.6 (Certified rational inverse).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Core.fundamental_mul_inverseWitness`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Core.fundamental_mul_inverseWitness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The Gauss–Jordan candidate is checked by an exact matrix product equal to identity for every core row.

**Theorem 1.7 (Square coefficients).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Core.diagonal_resistance`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Core.diagonal_resistance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Each diagonal weight equals one plus the interaction of the two darts of its edge.

**Theorem 1.8 (Cross coefficients).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Core.offDiagonal_resistance`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Core.offDiagonal_resistance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

For distinct edges, the cross coefficient equals the sum of the four interactions between their orientations.

## References

- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Core.W`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Core.base`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Core.dartEquiv`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Core.diagonal_resistance`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Core.endpoints`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Core.fundamental_mul_inverseWitness`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Core.offDiagonal_resistance`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Core.parallel_swap_coefficient`
