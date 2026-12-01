# Three short member loops simulate a lifted triangle

## Abstract

Three short member loops simulate a lifted triangle

**Theorem 1.1 (Three member contractions cost at most three R).**

Lean statement: `D5/S3/Topology/QuantitativeFillings/ThreeShortLoops.three_short_loops`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/QuantitativeFillings/ThreeShortLoops.three_short_loops` (`✓ std3`). ∎

*Citation.* Yotam Dikstein, Izhar Oppenheim, Inga Valentiner-Branth (2026). *Polynomial Swap Coboundary Expansion with Applications to LTCs and PCPs*. URL: <https://arxiv.org/abs/2611.16295v1>.

*Commentary.*

Three intersection paths run from the pair-intersection points to one common source vertex. Six member-center paths join those pair points to their respective member centers. Each center path is supported in its member and has length at most D1; each intersection path is supported in both corresponding members and has length at most D2. Assume that supported loops of length at most 2 D1 + 2 D2 + 1 in each of the three members have ambient contractions costing at most R genuine triangles. Then the first two lifted edges deform to the third lifted edge at cost at most 3 R.

The first comparison loop lies in the middle member, and the second lies in the last member. After a free intersection-path cancellation, the remaining loop lies in the first member. Each comparison loop has length at most 2 D1 + 2 D2. No bound is imposed on intermediate lengths. Native member contractions supply the ambient short-loop premise through the inclusion theorem.

## References

- Truth anchor: `D5/S3/Topology/QuantitativeFillings/ThreeShortLoops.three_short_loops`
- Dependency: [D5/S3/Topology/QuantitativeFillings/CountedDeformation](CountedDeformation.md)
