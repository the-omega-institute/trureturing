# Recursive atom orders and ranks of the remainder-one posets

## Abstract

Recursive atom orders and ranks of the remainder-one posets.

**Theorem 1.1 (Lexicographic atoms extend to recursive orders).**

Lean statement: `D5/S3/Combinatorics/Partitions/SaganSundaramShelling/RemainderOneOrdering.completed_lex_recursive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/SaganSundaramShelling/RemainderOneOrdering.completed_lex_recursive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Bruce E. Sagan; Sheila Sundaram (2026). *Ordered set partition posets*. DOI: [10.48550/arXiv.2506.23355](https://doi.org/10.48550/arXiv.2506.23355). URL: <https://arxiv.org/pdf/2506.23355v3#page=9>.

*Commentary.*

The order of the singleton atoms at the bottom is lexicographic. At higher intervals, put the covers above earlier siblings first and use local semimodularity to meet the exchange condition for the selected order.

Above the bottom, a cover removes exactly d separators. For ground size k + 1, a partition with s separators has rank one plus the integer quotient of k − s by d. Every native maximal partition has rank one plus the quotient of k by d, and the adjoined top has the next rank.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/SaganSundaramShelling/RemainderOneOrdering.completed_lex_recursive`
- Dependency: [D5/S3/Combinatorics/Partitions/SaganSundaramShelling/RemainderOneAtoms](RemainderOneAtoms.md)
- Dependency: [D5/S3/Combinatorics/Poset/RecursiveAtomOrdering](../../Poset/RecursiveAtomOrdering.md)
