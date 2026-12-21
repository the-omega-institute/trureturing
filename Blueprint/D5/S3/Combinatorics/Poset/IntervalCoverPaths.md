# Maximal chains and ascending cover paths

## Abstract

A finite closed interval's maximal chains have unique ascending listings by covers.

**Theorem 1.1 (Maximal chains as cover paths).**

Lean statement: `D5/S3/Combinatorics/Poset/IntervalCoverPaths.intervalMaxChain_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/IntervalCoverPaths.intervalMaxChain_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Bruce E. Sagan; Sheila Sundaram (2026). *Ordered set partition posets*. DOI: [10.48550/arXiv.2506.23355](https://doi.org/10.48550/arXiv.2506.23355). URL: <https://arxiv.org/pdf/2506.23355v3#page=9>.

*Commentary.*

Let x ≤ y in a finite partial order. A set is maximal among chains in [x,y] exactly when it is the vertex set of a unique ascending cover path from x to y.

Maximality inserts both endpoints. Every vertex with a strict successor in the chain has a least strict successor. An element strictly between consecutive vertices would be comparable with all chain vertices and could be inserted. An ascending cover path conversely permits no insertion between consecutive vertices or at either endpoint.

## References

- Truth anchor: `D5/S3/Combinatorics/Poset/IntervalCoverPaths.intervalMaxChain_iff`
