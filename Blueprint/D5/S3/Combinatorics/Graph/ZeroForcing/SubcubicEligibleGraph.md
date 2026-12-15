# Connected components of the eligible pair graph

## Abstract

An eligible pair joins nontwins with a common neighbor in the complement.

**Theorem 1.1 (Edges are the extendible pairs).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicEligibleGraph.adj_iff_mem_extendible`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicEligibleGraph.adj_iff_mem_extendible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a subcubic complement of ambient order at least five, the eligible graph on the support of a complement component joins exactly the pairs in the component’s extendible family at rank two. Singleton viability permits the ordinary zero-forcing criterion by distinguishing sources.

**Theorem 1.2 (Two roots cover the eligible graph).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicEligibleGraph.eligible_two_roots`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicEligibleGraph.eligible_two_roots` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the eligible graph has an edge, there are two roots such that each vertex is reachable from one of them in the eligible graph. A common neighbor and a distinguishing neighbor of an eligible pair furnish two adjacent complement roots with eligible neighbors. A two-edge complement walk preserves eligible reachability because a twin inherits the eligible neighbors of its twin. Induction on the complement walks from the roots then gives the cover.

**Theorem 1.3 (At most two eligible components).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicEligibleGraph.eligible_components_le_two`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicEligibleGraph.eligible_components_le_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any complement graph and any one of its connected components, the eligible graph on that component has at most two connected components if it contains an edge. The connected components are represented by the two roots.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicEligibleGraph.adj_iff_mem_extendible`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicEligibleGraph.eligible_components_le_two`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicEligibleGraph.eligible_two_roots`
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts](SubcubicComponentCounts.md)
