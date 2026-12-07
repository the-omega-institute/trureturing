# Actual subcomplex paths and local fillings

## Abstract

Actual subcomplex paths and local fillings

**Theorem 1.1 (Native member certificates give ambient certificates).**

Lean statement: `D5/S3/Topology/QuantitativeFillings/MemberFillings.shortFillings_of_local`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/QuantitativeFillings/MemberFillings.shortFillings_of_local` (`✓ std3`). ∎

*Citation.* Yotam Dikstein, Izhar Oppenheim, Inga Valentiner-Branth (2026). *Polynomial Swap Coboundary Expansion with Applications to LTCs and PCPs*. URL: <https://arxiv.org/abs/2611.16295v1>.

*Commentary.*

A supported ambient path has its initial singleton and every actual edge in the member. Restriction turns it into a native path of that subcomplex with the same length. The inclusion maps every elementary move and preserves genuine triangles and their exact counts. Consequently a native member contraction of each short loop supplies the ambient short-loop premise. Every intermediate path in the native certificate belongs to the member; vertex membership alone is insufficient for a non-induced subcomplex.

## References

- Truth anchor: `D5/S3/Topology/QuantitativeFillings/MemberFillings.shortFillings_of_local`
- Dependency: [D5/S3/Topology/QuantitativeFillings/ThreeShortLoops](ThreeShortLoops.md)
