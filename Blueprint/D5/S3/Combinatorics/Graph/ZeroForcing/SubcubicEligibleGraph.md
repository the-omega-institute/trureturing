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

If the eligible graph on a component of H has an edge, choose an eligible pair and a common H-neighbor of the pair. The two roots are this common neighbor and the pair endpoint adjacent in H to a vertex that distinguishes the endpoints. The distinguishing vertex shares that endpoint as a common H-neighbor with the first root. The other endpoint distinguishes the first root from the distinguishing vertex, giving an eligible edge incident to the first root. The second root has the original eligible edge. Along a two-edge walk in H, distinct nontwin ends are eligible and a twin inherits its twin's eligible neighbors. Induction gives reachability from one of the two roots for every vertex of the component.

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
