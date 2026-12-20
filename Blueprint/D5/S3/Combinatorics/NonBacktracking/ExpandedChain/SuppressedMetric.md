# The suppressed graph metric

## Abstract

The actual core transition allows every outgoing strand at the head except the reverse, with the original branch degree determining the probability.

**Theorem 1.1 (Core balance).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedMetric.coreTransition_stochastic`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedMetric.coreTransition_stochastic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Both the rows and columns sum to one by counting incident strands and excluding the reverse.

**Theorem 1.2 (Core irreducibility).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedMetric.coreTransition_irreducible`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedMetric.coreTransition_irreducible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The actual connected graph gives weak support connectivity, and balance converts it into positive directed reachability.

**Theorem 1.3 (A strand at every branch).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedMetric.exists_start_at`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedMetric.exists_start_at` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Every branch has an outgoing oriented strand.

**Theorem 1.4 (Connected branch support).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedMetric.core_connected`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedMetric.core_connected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The core strands connect all branch vertices.

**Theorem 1.5 (Crossing a branch cut).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedMetric.core_crosses_cut`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedMetric.core_crosses_cut` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

If two branches have different colors, an actual unoriented core edge has differently colored endpoints.

**Theorem 1.6 (Exact suppression identity).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedMetric.dart_kemeny_suppressed`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedMetric.dart_kemeny_suppressed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

For a finite connected simple graph of minimum degree at least two with a branch, K + 1/2 equals the actual core edge-length quadratic divided by twice the original edge count.

## References

- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedMetric.coreTransition_irreducible`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedMetric.coreTransition_stochastic`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedMetric.core_connected`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedMetric.core_crosses_cut`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedMetric.dart_kemeny_suppressed`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedMetric.exists_start_at`
- Dependency: [D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreSupport](CoreSupport.md)
- Dependency: [D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore](SuppressedCore.md)
