# Prime cyclic voltage covers

## Abstract

Every finite simple graph admits a prime cyclic cover with no four-cycle and connected preimages of connected induced subgraphs containing a nonempty closed trail.

**Theorem 1.1 (A prime-fold cover with connected lifts of cyclic restrictions).**

Lean statement: `D5/S3/Combinatorics/Graph/Kempe/VoltageCover.exists_prime_cover`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Kempe/VoltageCover.exists_prime_cover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Index the unoriented edges and orient each by a fixed ordering of the vertices. Give edge i the voltage 2ⁱ in its chosen direction and −2ⁱ in reverse. Work modulo a prime exceeding the sum of the positive edge labels. A nonempty trail uses distinct edges. The positive and negative label sums have different binary supports and are both smaller than the prime, so their difference is nonzero modulo the prime.

The cover joins two lifted vertices when their base vertices are adjacent and the sheet at the target is the sheet at the source plus the directed voltage. Projection is locally bijective. Opposite vertices in a lifted four-cycle cannot project to the same vertex, since they are distinct neighbors of a common vertex. Its projection would be a closed trail with zero voltage, so no four-cycle exists.

In a preconnected induced subgraph with a nonempty closed trail, each lifted traversal of that trail advances the sheet by the same nonzero voltage. Its multiples visit every sheet over the start vertex. Lifting base paths from that vertex reaches every vertex of the preimage.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Kempe/VoltageCover.exists_prime_cover`
- Dependency: [D5/S3/Combinatorics/Graph/CutComplex/CutShelling](../CutComplex/CutShelling.md)
- Dependency: [D5/S3/ConceptDynamics/GraphColoring/GraphCoverDomination](../../../ConceptDynamics/GraphColoring/GraphCoverDomination.md)
