# A six-link Ramsey chain on thirteen vertices

## Abstract

The common five-edge link allows a monochromatic terminal copy to extend to a Ramsey chain.

**Theorem 1.1 (From ordinary forcing to chain forcing).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/Chain.chain_from_ordinary`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/Chain.chain_from_ordinary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let G be a simple graph on ten vertices with six edges and maximum degree at most three, containing a copy of the disjoint union of a three-vertex path and three single edges. If every two-coloring on thirteen vertices contains a monochromatic copy of G, every such coloring contains a Ramsey chain ending at G.

Reserve the six-edge terminal copy and then find an available monochromatic five-edge link. The 67 or more available edges force four disjoint edges of one color. Reserve matchings of sizes four, three, two, and one in descending order. Before the last three choices at least 63, 60, and 58 edges remain, respectively. Every link avoids all previously reserved edges. The smaller matching templates embed into the larger ones, the four-edge matching embeds into the five-edge link, and that link embeds into G.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/Chain.chain_from_ordinary`
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/LinkCopies](LinkCopies.md)
