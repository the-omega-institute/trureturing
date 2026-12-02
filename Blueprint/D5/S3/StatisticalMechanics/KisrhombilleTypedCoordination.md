# Type-resolved kisrhombille coordination

## Abstract

Weighted symmetry of type-resolved shells and closed balls.

In the triangular-lattice simplex-inclusion graph, tags 0, 1–3 and 4–5 represent vertices, edges and faces, respectively. The class multiplicities at an integer anchor are 1, 3 and 2. The representatives at the origin have tags 0, 1 and 4. Adjacency includes direct vertex–face incidence.

**Theorem 1.1 (Weighted shell symmetry).**

$$\forall n: \mathbb{N}, \forall s: Simplex, \forall t: Simplex, \operatorname{m}\left(\operatorname{c}\left(s\right)\right) \cdot \operatorname{shell}\left(s, n, \operatorname{c}\left(t\right)\right) = \operatorname{m}\left(\operatorname{c}\left(t\right)\right) \cdot \operatorname{shell}\left(t, n, \operatorname{c}\left(s\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/KisrhombilleTypedCoordination.weighted_shell` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The shell counts simplices in a destination class at exactly distance n. Translation and the lattice rotation (i,j) ↦ (−j,i+j) act transitively on each class. Thus the first product counts anchored ordered pairs with source class c(s). Reversing each pair and translating its new source to the origin sends (t,u,z) to (u,t,−z) and exchanges the two classes.

**Theorem 1.2 (Weighted closed-ball symmetry).**

$$\forall n: \mathbb{N}, \forall s: Simplex, \forall t: Simplex, \operatorname{m}\left(\operatorname{c}\left(s\right)\right) \cdot \operatorname{ball}\left(s, n, \operatorname{c}\left(t\right)\right) = \operatorname{m}\left(\operatorname{c}\left(t\right)\right) \cdot \operatorname{ball}\left(t, n, \operatorname{c}\left(s\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/KisrhombilleTypedCoordination.weighted_ball` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The closed ball uses distances at most n. The triangle inequality places the entire ball in the union of face-root shells through radius d(F,s)+n, so the same reversal counts finite sets. Both identities allow arbitrary roots, equal classes and radius zero.

**Theorem 1.3 (The first two shell matrices).**

$$\forall X: \operatorname{Fin}\left(3\right), \forall Y: \operatorname{Fin}\left(3\right), \operatorname{shell}\left(\operatorname{root}\left(X\right), 0, Y\right) = 1_{X = Y} \land \operatorname{shell}\left(\operatorname{root}\left(X\right), 1, Y\right) = \operatorname{shellOneMatrix}\left(X, Y\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/KisrhombilleTypedCoordination.initial_shells` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At radius zero the typed shell contains only the root when X = Y and is empty otherwise. At radius one adjacency bounds both anchor coordinates between −1 and 1. Checking support inclusion on that finite window gives rows (0,6,6), (2,0,2) and (3,3,0) in vertex, edge and face order.

The type-resolved statement is from formalization request #942. OEIS A298040 revision 36, Crossrefs, identifies the three aggregate coordination sequences.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/KisrhombilleTypedCoordination.initial_shells`
- Truth anchor: `D5/S3/StatisticalMechanics/KisrhombilleTypedCoordination.weighted_ball`
- Truth anchor: `D5/S3/StatisticalMechanics/KisrhombilleTypedCoordination.weighted_shell`
- Dependency: [D5/S3/StatisticalMechanics/KisrhombilleVertexCoordination](KisrhombilleVertexCoordination.md)
