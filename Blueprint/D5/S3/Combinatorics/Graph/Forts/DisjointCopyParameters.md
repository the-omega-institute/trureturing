# Fort parameters of disjoint copies

## Abstract

Fort packing and equal forcing numbers scale with the number of disjoint copies.

**Theorem 1.1 (Exact fort packing number).**

Lean statement: `D5/S3/Combinatorics/Graph/Forts/DisjointCopyParameters.fortPackingNumber_graph`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/DisjointCopyParameters.fortPackingNumber_graph` (`✓ std3`). ∎

*Citation.* Seyed Ahmad Mojallal (2026). *On two open problems concerning fractional zero forcing*. URL: <https://arxiv.org/abs/2612.08785v1>.

*Commentary.*

This is the identical-copy case of Lemma 2.2. For the upper bound the Lean proof shrinks each packed fort to an embedded fort and groups the results by their copy indices. Within each copy the results remain disjoint and nonempty. For the lower bound, lift a maximum seed packing into every copy.

**Theorem 1.2 (Exact forcing numbers when the seed values agree).**

Lean statement: `D5/S3/Combinatorics/Graph/Forts/DisjointCopyParameters.integral_forcingNumbers_graph`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/DisjointCopyParameters.integral_forcingNumbers_graph` (`✓ std3`). ∎

*Citation.* Seyed Ahmad Mojallal (2026). *On two open problems concerning fractional zero forcing*. URL: <https://arxiv.org/abs/2612.08785v1>.

*Commentary.*

Lemma 2.2 gives both additivity laws. The Lean proof in the equal-forcing case restricts a cover to a feasible fractional cover in each copy. The union of minimum seed transversals also gives a transversal in the union. If the fractional and ordinary seed values agree, these lower and upper bounds squeeze both union values to the common seed value times the number of copies. The result includes an empty index type.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/DisjointCopyParameters.fortPackingNumber_graph`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/DisjointCopyParameters.integral_forcingNumbers_graph`
- Dependency: [D5/S3/Combinatorics/Graph/Forts/DisjointCopies](DisjointCopies.md)
