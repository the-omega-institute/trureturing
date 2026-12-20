# The source metric on a graph subdivision

## Abstract

Equations (2.3) and (2.4) define the directed-edge nonbacktracking chain and its mean first hitting time. Subdivision geometry identifies its actual darts with expanded states.

**Definition 1.1 (Directed-edge Kemeny constant).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SourceMetric.dartKemeny`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SourceMetric.dartKemeny` (`✓ std3`).

*Citation.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Use the existing TailHittingTime transition and the uniform double average of first-hit means with zero self-hitting time.

**Theorem 1.2 (First-hit invariance).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SourceMetric.first_hit_relabel`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SourceMetric.first_hit_relabel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

An equivalence of state spaces intertwining kernels preserves first-hit means by induction on censored horizons.

**Theorem 1.3 (Kemeny invariance).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SourceMetric.uniform_kemeny_relabel`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SourceMetric.uniform_kemeny_relabel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The same equivalence preserves the uniform double average.

**Theorem 1.4 (Metric and edge count of a subdivision).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SourceMetric.dart_kemeny_of_subdivision`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SourceMetric.dart_kemeny_of_subdivision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The exact internal and terminal successor laws identify the two Markov kernels and yield the edge count and length quadratic.

**Theorem 1.5 (Unique nonreversing continuation).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SourceMetric.unique_next_at_degree_two`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SourceMetric.unique_next_at_degree_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

At a degree-two head, the two outgoing darts include the reverse, leaving exactly one possible nonreversing next dart.

**Theorem 1.6 (Metric from strand geometry).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SourceMetric.dart_kemeny_of_strands`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SourceMetric.dart_kemeny_of_strands` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Entry, exit, internal steps, disjoint branch and internal positions, and reversal give the successor laws required for the subdivision identity.

## References

- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SourceMetric.dartKemeny`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SourceMetric.dart_kemeny_of_strands`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SourceMetric.dart_kemeny_of_subdivision`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SourceMetric.first_hit_relabel`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SourceMetric.uniform_kemeny_relabel`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SourceMetric.unique_next_at_degree_two`
- Dependency: [D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Kemeny](Kemeny.md)
- Dependency: [D5/S3/Combinatorics/NonBacktracking/TailHittingTime](../TailHittingTime.md)
