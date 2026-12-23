# Recursive atom orderings and cover paths

## Abstract

Recursive atom orderings and cover paths.

**Theorem 1.1 (Earlier paths can be exchanged across one vertex).**

Lean statement: `D5/S3/Combinatorics/Poset/RecursiveAtomOrdering.pairwise_path_shelling`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/RecursiveAtomOrdering.pairwise_path_shelling` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Michelle L. Wachs (2006). *Poset topology: tools and applications*. URL: <https://arxiv.org/pdf/math/0602226v2#page=71>.

*Commentary.*

Realize recursive atom orders as injective cover positions that depend on the entire saturated prefix. Compare saturated paths to the same endpoint lexicographically by these positions.

For an earlier path C and a later path D, there is a path E earlier than D for which the vertices of D absent from E form a singleton. That single vertex does not belong to C. The proof follows a common initial edge recursively or uses the first common vertex after the paths diverge and the recursive atom exchange condition.

## References

- Truth anchor: `D5/S3/Combinatorics/Poset/RecursiveAtomOrdering.pairwise_path_shelling`
- Dependency: [D5/S3/Combinatorics/Poset/IntervalCoverPaths](IntervalCoverPaths.md)
