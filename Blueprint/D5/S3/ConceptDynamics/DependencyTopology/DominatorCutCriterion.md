# Dominator Cut Criterion

## Abstract

Dominance is exactly deletion disconnection unless the deleted vertex is both root and target.

A directed path of a relation edge on a type V is a finite chain of edge steps. A vertex u dominates a target v from a root when every directed path from the root to v contains u. Deleting u retains exactly the edges whose two endpoints are both different from u. A dominator distinct from its target cuts every rooted path to that target. This document proves the converse and the resulting exact criterion. Dominators are a classical notion in the analysis of flow graphs; their characterization by single-vertex deletion is folklore, and no numbered statement of it with a page reference is known to us.

**Definition 1.1 (Paths that avoid a vertex survive its deletion).**

$$\begin{gathered}\forall V: \operatorname{Type},\\{}edge: V \to V \to \operatorname{Prop},\\{}deleted: V,\\{}first, last: V,\\{}path: \operatorname{DirectedPath}\left(edge, first, last\right),\\{}\operatorname{toDeleteVertex}\left(path\right): (\neg \operatorname{Contains}\left(path, deleted\right)) \to \operatorname{DirectedPath}\left(\operatorname{deleteVertex}\left(edge, deleted\right), first, last\right).\end{gathered}$$

*Formalization.* `D5/S3/ConceptDynamics/DependencyTopology/DominatorCutCriterion.toDeleteVertex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The construction recurses on the path. The empty path at an endpoint is kept. At a step from first to second, the vertex first differs from deleted because the path avoids its own start, and second differs from deleted because the remaining path starts at second and avoids deleted. Hence the step is an edge of the deleted relation, and the recursion lifts the remaining path.

**Theorem 1.2 (Deletion disconnection forces dominance).**

$$\begin{gathered}\forall V: \operatorname{Type},\\{}root, u, v: V,\\{}edge: V \to V \to \operatorname{Prop},\\{}\neg \operatorname{Nonempty}\left(\operatorname{DirectedPath}\left(\operatorname{deleteVertex}\left(edge, u\right), root, v\right)\right) \Rightarrow \operatorname{Dominates}\left(root, edge, u, v\right).\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/DependencyTopology/DominatorCutCriterion.dominates_of_unreachable_after_delete` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take any directed path from the root to v in the original relation. If it avoided u, the lift above would be a directed path from the root to v in the deleted relation, contrary to the hypothesis. So every such path contains u.

No condition on u, the root or v is needed. When u, the root and v coincide, the empty path at the root lies in the deleted relation, so the hypothesis is false and the implication holds vacuously.

**Theorem 1.3 (Dominance is single-vertex deletion disconnection unless u, the root and v coincide).**

$$\begin{gathered}\forall V: \operatorname{Type},\\{}root, u, v: V,\\{}edge: V \to V \to \operatorname{Prop},\\{}(u \neq v \lor root \neq v) \Rightarrow\\{}(\operatorname{Dominates}\left(root, edge, u, v\right) \Leftrightarrow \neg \operatorname{Nonempty}\left(\operatorname{DirectedPath}\left(\operatorname{deleteVertex}\left(edge, u\right), root, v\right)\right)).\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/DependencyTopology/DominatorCutCriterion.dominates_iff_unreachable_after_delete` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The reverse implication is the previous theorem. For the forward implication with u different from v, a path of the deleted relation maps back to an original path avoiding u, which contradicts dominance; this is `D5/S3/ConceptDynamics/DependencyTopology/DominatorCut.unreachable_after_delete_of_dominates`. When u equals v, the hypothesis makes the root different from v. A path of the deleted relation that ends at the deleted vertex has no last step, because that step would enter the deleted vertex, so it is the empty path and starts there. Its start is the root, which is different from v, so no such path exists.

The hypothesis cannot be removed. If u, the root and v are one vertex, dominance holds because every path contains its own end, while the empty path at the root survives the deletion; the equivalence then fails for every type and every relation. When u equals v and the root is different, both sides hold. On the chain from 0 to 3 through 1 and 2 with the extra edge from 1 to 3, the vertex 1 dominates 3 from 0, while deleting 2 leaves the path through the extra edge, so 2 does not dominate 3.

## References

- Truth anchor: `D5/S3/ConceptDynamics/DependencyTopology/DominatorCut.unreachable_after_delete_of_dominates`
- Truth anchor: `D5/S3/ConceptDynamics/DependencyTopology/DominatorCutCriterion.dominates_iff_unreachable_after_delete`
- Truth anchor: `D5/S3/ConceptDynamics/DependencyTopology/DominatorCutCriterion.dominates_of_unreachable_after_delete`
- Truth anchor: `D5/S3/ConceptDynamics/DependencyTopology/DominatorCutCriterion.toDeleteVertex`
- Dependency: [D5/S3/ConceptDynamics/DependencyTopology/DominatorCut](DominatorCut.md)
