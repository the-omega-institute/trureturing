# Completeness of the Native Matching Walk

## Abstract

The original alternating walk reaches every vertex in its matching component within the number of available labels.

Let P(k) be the original fixed-point-free involutive partner maps on Fin(2k), and let e(k) pair consecutive labels. The native walk starts at x, traverses an identity edge on its first step, then a matching edge, and repeats these two colours. Component(p,x,y) is connectivity in the union of the identity and p edges. Its definition uses Connected(matchingPerm(p),matchingPerm(e(k)),x,y), so its rotation permutation is matchingPerm(p) * matchingPerm(e(k)). This is the graph of Coulter and Do, arXiv:2506.04002v1, Definition 4.1, with every label shifted down by one. Decide denotes Boolean truth, and Mod denotes the natural-number remainder.

**Theorem 1.1 (Step Parity and Product Orbit).**

$$\forall k \in Nat,\; \forall p \in \operatorname{P}\left(k\right),\; \forall x \in \operatorname{Fin}\left(2 \cdot k\right),\; \forall n \in Nat,\; \operatorname{Decide}\left(\operatorname{SameCycle}\left(\operatorname{matchingPerm}\left(p\right) \cdot \operatorname{matchingPerm}\left(\operatorname{e}\left(k\right)\right), x, \operatorname{walk}\left(p, x, n\right)\right)\right) = \operatorname{Decide}\left(\operatorname{Mod}\left(n, 2\right) = 0\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/DeformedJucysMurphyWalk.walk_colour` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Coulter, Xavier; Do, Norman (2025). *From Weingarten calculus for real Grassmannians to deformations of monotone Hurwitz numbers and Jucys–Murphy elements*. DOI: [10.48550/arXiv.2506.04002](https://doi.org/10.48550/arXiv.2506.04002). URL: <https://arxiv.org/abs/2506.04002v1>.

*Commentary.*

A native walk position lies in the product orbit of its starting vertex exactly when its step index is even. The other parity is the distinct orbit exchanged by either matching. This parity identity determines the Boolean tracked by the maximum-anchored charge scan.

**Theorem 1.2 (Every Component Vertex Occurs Before Step 2k).**

$$\forall k \in Nat,\; \forall p \in \operatorname{P}\left(k\right),\; \forall x \in \operatorname{Fin}\left(2 \cdot k\right),\; \forall y \in \operatorname{Fin}\left(2 \cdot k\right),\; \operatorname{Component}\left(p, x, y\right) \Leftrightarrow \left(\exists n \in Nat,\; n < 2 \cdot k \land \operatorname{walk}\left(p, x, n\right) = y\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/DeformedJucysMurphyWalk.walk_covers_component` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Coulter, Xavier; Do, Norman (2025). *From Weingarten calculus for real Grassmannians to deformations of monotone Hurwitz numbers and Jucys–Murphy elements*. DOI: [10.48550/arXiv.2506.04002](https://doi.org/10.48550/arXiv.2506.04002). URL: <https://arxiv.org/abs/2506.04002v1>.

*Commentary.*

Two steps apply the product of the matching and identity permutations. The two-orbit decomposition puts even and odd positions in disjoint product orbits. Equal visited vertices therefore have the same position parity, and equality propagates along their tails. In the shortest first-hit prefix of the native walk to y, a repeated vertex would remove an even closed segment and yield an earlier visit to y. The entire shortest-walk prefix is consequently injective into Fin(2k), which bounds its last index strictly by 2k. Conversely, each native step is an actual graph edge.

No simplicity assumption is imposed on the union graph: an identity edge may also be a p edge. Such a doubled edge is a two-vertex component, whose product permutation has two singleton orbits. Those orbits are retained throughout. The theorem includes every k; when k=0 there are no input vertices. This is a traversal theorem for the existing native algorithm. It neither constructs a coset-type partition nor asserts the cut/join/twist count or either clause of Coulter–Do Conjecture 5.8.

## References

- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/DeformedJucysMurphyWalk.walk_colour`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/DeformedJucysMurphyWalk.walk_covers_component`
- Dependency: [D5/S0/Certificates/Combinatorics/DeformedJucysMurphyNoncommutation](../../../S0/Certificates/Combinatorics/DeformedJucysMurphyNoncommutation.md)
- Dependency: [D5/S3/Combinatorics/PerfectMatchings/InvolutionOrbitSplit](InvolutionOrbitSplit.md)
