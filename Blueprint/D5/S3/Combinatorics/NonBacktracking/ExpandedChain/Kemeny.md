# Kemeny constant of the expanded chain

## Abstract

The uniform average for the directed-edge chain uses the zero-diagonal convention of equations (2.3)–(2.4).

**Definition 1.1 (Uniform target average).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Kemeny.targetAverage`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Kemeny.targetAverage` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Average first-hit means from a fixed initial state across the finite target space.

**Definition 1.2 (Uniform double average).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Kemeny.uniformKemeny`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Kemeny.uniformKemeny` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Average the uniform target averages over the initial states.

**Theorem 1.3 (Symmetric fundamental interaction).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Kemeny.interaction_symm`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Kemeny.interaction_symm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The interaction Zᵢᵢ + Zⱼⱼ − Zᵢⱼ − Zⱼᵢ is unchanged by interchanging i and j.

**Theorem 1.4 (Start-independent exact average).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Kemeny.expanded_target_average`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Kemeny.expanded_target_average` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

For positive lengths and an irreducible doubly stochastic core Q, each start yields the sum of the length binomial terms and half the ordered interaction sum, divided by total dart length.

**Theorem 1.5 (Expanded Kemeny average).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Kemeny.expanded_uniform_kemeny`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Kemeny.expanded_uniform_kemeny` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The same expression gives the uniform double average.

**Theorem 1.6 (Paired total length).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Kemeny.total_length_of_pairs`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Kemeny.total_length_of_pairs` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The two orientations indexed by each edge contribute twice that edge length.

**Theorem 1.7 (Unoriented edge-length identity).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Kemeny.expanded_edge_quadratic`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Kemeny.expanded_edge_quadratic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

With equal lengths in the two orientations, K + 1/2 is the homogeneous edge-length quadratic divided by twice the total unoriented length.

## References

- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Kemeny.expanded_edge_quadratic`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Kemeny.expanded_target_average`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Kemeny.expanded_uniform_kemeny`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Kemeny.interaction_symm`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Kemeny.targetAverage`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Kemeny.total_length_of_pairs`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Kemeny.uniformKemeny`
- Dependency: [D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Expansion](Expansion.md)
