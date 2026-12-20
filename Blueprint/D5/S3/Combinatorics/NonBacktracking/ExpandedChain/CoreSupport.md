# Balance and support connectivity

## Abstract

A finite doubly stochastic matrix has no one-way flow across a directed-reachability cut.

**Theorem 1.1 (Weak to directed reachability).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreSupport.irreducible_of_connected_support`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreSupport.irreducible_of_connected_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

When the positive support is weakly connected, zero flow out of a reachable set forces zero flow into it by balance, proving irreducibility.

## References

- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreSupport.irreducible_of_connected_support`
- Dependency: [D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Fundamental](Fundamental.md)
