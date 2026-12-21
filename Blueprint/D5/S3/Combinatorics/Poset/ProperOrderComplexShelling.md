# Shellability of the proper order complex

## Abstract

Shellability of the proper order complex.

**Theorem 1.1 (Rooted recursive atom orders shell a finite graded proper part).**

Lean statement: `D5/S3/Combinatorics/Poset/ProperOrderComplexShelling.properOrderComplex_shelling_of_rao`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/ProperOrderComplexShelling.properOrderComplex_shelling_of_rao` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Michelle L. Wachs (2006). *Poset topology: tools and applications*. URL: <https://arxiv.org/pdf/math/0602226v2#page=71>.

*Commentary.*

In a finite bounded partial order whose rank increases by one on each cover and whose top rank exceeds its bottom rank by at least two, deleting the endpoints identifies saturated paths with facets of the proper order complex.

All such facets have cardinality equal to the rank difference minus one. The lexicographic path exchange induces the pairwise facet shelling criterion. For a chain complex carried by an order embedding whose image is the entire vertex region, transport the shelling along the induced facet equivalence.

The empty-face completion adjoins the empty face to the set of nonempty chains. With no nonempty chains it has one facet of cardinality zero, and the exchange condition has no ordered pair to test.

## References

- Truth anchor: `D5/S3/Combinatorics/Poset/ProperOrderComplexShelling.properOrderComplex_shelling_of_rao`
- Dependency: [D5/S3/Combinatorics/Poset/RecursiveAtomOrdering](RecursiveAtomOrdering.md)
