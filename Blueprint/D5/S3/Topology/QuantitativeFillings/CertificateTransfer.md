# Finite counted-nerve filling transfer

## Abstract

Finite counted-nerve filling transfer

**Theorem 1.1 (Finite counted-nerve filling transfer).**

Lean statement: `D5/S3/Topology/QuantitativeFillings/CertificateTransfer.counted_nerve_filling_transfer`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/QuantitativeFillings/CertificateTransfer.counted_nerve_filling_transfer` (`✓ std3`). ∎

*Citation.* Yotam Dikstein, Izhar Oppenheim, Inga Valentiner-Branth (2026). *Polynomial Swap Coboundary Expansion with Applications to LTCs and PCPs*. URL: <https://arxiv.org/abs/2611.16295v1>.

*Commentary.*

Let D1, D2 and R be natural numbers. An indexed family of nonempty actual subcomplexes covers every source edge, including singleton edges and therefore vertices. Every pair of vertices in one member admits a path of length at most D1 supported in that member. Every pair of vertices shared by two members admits a path of length at most D2 supported in both. Each native member loop of length at most 2 D1 + 2 D2 + 1 has a native contraction with at most R genuine triangles. A nerve face requires a common source vertex; equal members retain their distinct indices.

There exist canonical centers and symmetric pair-intersection choices, and hence source lifts fixed before the source loop. Every source loop p of length n has one nerve loop Q without stutters and of length at most n, a source connector C, and a deformation to C followed by lift(Q) and reverse(C) costing at most 3 R n. For every natural a, a supplied finite contraction of that same Q costing at most a yields a contraction of p costing at most 3 R (n+a). Backtracks and stutters are free, both directions of every move are allowed, and intermediate lengths are unrestricted. R=0 and n=0 are included. There is no global finiteness or connectivity assumption and no unconditional zero-times-infinite-area assertion.

## References

- Truth anchor: `D5/S3/Topology/QuantitativeFillings/CertificateTransfer.counted_nerve_filling_transfer`
- Dependency: [D5/S3/Topology/QuantitativeFillings/Canonicalization](Canonicalization.md)
- Dependency: [D5/S3/Topology/QuantitativeFillings/MemberFillings](MemberFillings.md)
- Dependency: [D5/S3/Topology/QuantitativeFillings/StutterNormalization](StutterNormalization.md)
