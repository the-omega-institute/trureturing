# A quarter lower bound for finite group heap discrepancy

## Abstract

How many heap comparisons must fail when the involution counts differ?

**Theorem 1.1 (Unequal involution counts).**

Lean statement: `D5/S3/Quantum/AURICOmega/FiniteGroupHeapDiscrepancy.heap_discrepancy_quarter`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/FiniteGroupHeapDiscrepancy.heap_discrepancy_quarter` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let p be a bijection between finite groups G and H with different numbers of nonidentity involutions. At least one quarter of the ordered triples (x,y,z) fail the equality p(xy⁻¹z) = p(x)p(y)⁻¹p(z). Reversing the bijection preserves the number of failures. A surplus in G forces a left-difference row with no strict majority. Two double counts compare its disagreements with the failed triples.

The identity bijection has zero failures, so the count hypothesis cannot simply be removed. The covers in Omega Mathematics §1.3 have 13 and 1 nonidentity involutions. An exhibited relabeling fails on 27,648 of 48³ triples and attains the bound.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/FiniteGroupHeapDiscrepancy.heap_discrepancy_quarter`
