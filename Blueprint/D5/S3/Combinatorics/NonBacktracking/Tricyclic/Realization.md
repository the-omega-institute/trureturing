# Simple subdivisions of the classified cores

## Abstract

The vertex carrier is the sum of the branch set and individual edge-indexed interior positions. Adjacency consists of consecutive positions of a strand, in either direction.

**Definition 1.1 (Actual simple graph).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.realization`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.realization` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The admissibility conditions exclude self-edges and duplicated segments.

**Definition 1.2 (Actual dart equivalence).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.strandLabel`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.strandLabel` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The directed positions give a bijection with darts of the constructed simple graph.

**Theorem 1.3 (Branch coordinate).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.tailBranch_val`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.tailBranch_val` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The branch label of a dart has the value of its row tail.

**Theorem 1.4 (Dart tail coordinate).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.strandLabel_fst`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.strandLabel_fst` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The graph dart starts at the directed position of the labeled strand.

**Theorem 1.5 (Dart head coordinate).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.strandLabel_snd`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.strandLabel_snd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The graph dart ends at the next directed position.

**Theorem 1.6 (Entry geometry).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.strand_entry`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.strand_entry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Index zero starts at the corresponding tail branch.

**Theorem 1.7 (Exit geometry).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.strand_exit`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.strand_exit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The last position ends at the corresponding head branch.

**Theorem 1.8 (Interior geometry).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.strand_interior_start`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.strand_interior_start` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

A noninitial directed position has an interior tail.

**Theorem 1.9 (Dart reversal).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.strand_reversal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.strand_reversal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The reverse graph dart has the reversed strand and reflected position.

**Theorem 1.10 (Branch degree).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.branch_degree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.branch_degree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Branch degrees equal the core dart incidence counts.

**Theorem 1.11 (Interior degree).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.interior_degree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.interior_degree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Every internal vertex has degree two.

**Theorem 1.12 (Internal step).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.strand_step`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.strand_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Consecutive internal positions give legal nonreversing steps.

**Theorem 1.13 (Internal successor equivalence).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.strand_internal_legal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.strand_internal_legal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

At an internal position the next legal dart is the following position, uniquely.

**Theorem 1.14 (Terminal successor equivalence).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.strand_terminal_legal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.strand_terminal_legal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

A terminal dart may continue precisely at position zero of a legal next core dart.

**Theorem 1.15 (Vertex count).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.realization_vertex_count`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.realization_vertex_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The realization has total edge length minus two vertices.

**Theorem 1.16 (Edge count).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.realization_edge_count`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.realization_edge_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The realization has total edge length edges.

**Theorem 1.17 (Degree lower bound).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.realization_min_degree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.realization_min_degree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The realization has minimum degree at least two.

**Theorem 1.18 (Connectivity).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.realization_connected`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.realization_connected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Positive core paths and the internal segments give connectivity of the realization.

**Theorem 1.19 (Real quadratic).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.core_edge_quadratic`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.core_edge_quadratic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The actual generic edge quadratic for the row transition agrees with the certified rational length value.

**Theorem 1.20 (Exact metric).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.realization_kemeny`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.realization_kemeny` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The realized graph's dart Kemeny constant plus one half equals the row numerator divided by twice the total edge length.

## References

- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.branch_degree`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.core_edge_quadratic`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.interior_degree`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.realization`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.realization_connected`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.realization_edge_count`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.realization_kemeny`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.realization_min_degree`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.realization_vertex_count`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.strandLabel`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.strandLabel_fst`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.strandLabel_snd`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.strand_entry`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.strand_exit`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.strand_interior_start`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.strand_internal_legal`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.strand_reversal`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.strand_step`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.strand_terminal_legal`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization.tailBranch_val`
- Dependency: [D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SourceMetric](../ExpandedChain/SourceMetric.md)
- Dependency: [D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport](CoreSupport.md)
- Dependency: [D5/S3/Combinatorics/NonBacktracking/Tricyclic/DartQuadratic](DartQuadratic.md)
- Dependency: [D5/S3/Combinatorics/NonBacktracking/Tricyclic/Lengths](Lengths.md)
