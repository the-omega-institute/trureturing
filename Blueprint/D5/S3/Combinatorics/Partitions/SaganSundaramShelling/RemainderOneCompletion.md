# Local semimodularity after adding a top

## Abstract

Local semimodularity after adding a top.

**Theorem 1.1 (Two covers have a common cover below their common upper bound).**

Lean statement: `D5/S3/Combinatorics/Partitions/SaganSundaramShelling/RemainderOneCompletion.local_semimodular_withTop`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/SaganSundaramShelling/RemainderOneCompletion.local_semimodular_withTop` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Bruce E. Sagan; Sheila Sundaram (2026). *Ordered set partition posets*. DOI: [10.48550/arXiv.2506.23355](https://doi.org/10.48550/arXiv.2506.23355). URL: <https://arxiv.org/pdf/2506.23355v3#page=9>.

*Commentary.*

For a native common upper bound, overlapping runs can be extended within their coarse block until both covers reach the same partition. Disjoint runs can be merged independently.

With an adjoined greatest element, the same construction applies when the two runs fit in a native common coarsening. If overlapping runs cannot be extended far enough, both children are maximal among native partitions and the new top covers them.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/SaganSundaramShelling/RemainderOneCompletion.local_semimodular_withTop`
- Dependency: [D5/S3/Combinatorics/Partitions/SaganSundaramShelling/RemainderOneCovers](RemainderOneCovers.md)
