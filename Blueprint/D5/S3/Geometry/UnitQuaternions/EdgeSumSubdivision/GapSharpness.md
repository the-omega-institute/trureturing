# Sharpness of the gap law

## Abstract

Over all edges with different norms of iterated edge-sum faces, the gap has the supremum one exactly when there are at least three labels, and the value one is not attained. For two labels the gap has a maximum smaller than one.

The product of the norms of two vertices of an iterated edge-sum face exceeds their inner product by at most one. The theorem shows that the bound cannot be improved for the edges whose vertices have different norms, provided that there are at least three labels, and it gives the best bound for two labels.

**Definition 1.1 (The gap of two integer vectors).**

$$\begin{aligned}\forall I: \operatorname{Type}, [\operatorname{Fintype}\left(I\right)] \forall t: \mathbb{N}, \forall x, y: I \to \mathbb{Z}, \\\operatorname{gap}\left(t, x, y\right) = \sqrt{\operatorname{form}\left(t, x, x\right)} \cdot \sqrt{\operatorname{form}\left(t, y, y\right)} - \operatorname{form}\left(t, x, y\right)\end{aligned}$$

*Formalization.* `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/GapSharpness.gap` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For the positive definite form ∑ x(k)² + t(∑ x(k))² the gap is the product of the two norms minus the inner product. It is nonnegative by the Cauchy–Schwarz inequality.

**Theorem 1.2 (The supremum over edges with different norms).**

$$\begin{aligned}\forall I: \operatorname{Type}, [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)] \forall t: \mathbb{N}, \\\operatorname{let} G:= \{\operatorname{gap}\left(t, \operatorname{face}\left(\operatorname{standardRoot}, w, i\right), \operatorname{face}\left(\operatorname{standardRoot}, w, j\right)\right): w \in \operatorname{List}\left(\operatorname{Option}\left(I\right)\right), i, j\in I,\\\operatorname{form}\left(t, \operatorname{face}\left(\operatorname{standardRoot}, w, i\right), \operatorname{face}\left(\operatorname{standardRoot}, w, i\right)\right) \ne \operatorname{form}\left(t, \operatorname{face}\left(\operatorname{standardRoot}, w, j\right), \operatorname{face}\left(\operatorname{standardRoot}, w, j\right)\right)\};\\\left(\neg 1 \in G\right) \land \left((\operatorname{IsLUB}\left(G, 1\right) \Leftrightarrow 3 \le \operatorname{card}\left(I\right)) \land (\operatorname{card}\left(I\right) = 2 \Rightarrow \operatorname{IsGreatest}\left(G, \sqrt{(1 + t) \cdot (2 + 4 \cdot t)} - (1 + 2 \cdot t)\right))\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/GapSharpness.isLUB_gap_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

G is the set of the gaps of all edges with different norms, over all addresses. The edges with equal norms have gap one. On the other edges the value one does not occur, and it is the least upper bound of the gaps exactly when there are at least three labels. For two labels the gaps have the maximum √((1+t)(2+4t)) − (1+2t). For t = 0 this is √2 − 1.

Let there be three different labels i, j and k. If the corner letter k is repeated l times, the vertices p and q with the labels i and j become p + lc and q + lc, where c is the vertex with the label k. The gap of this edge converges to half of |p−q|² − ⟨p−q,c⟩²/|c|² as l grows. Along the addresses that consist of a letters k, one letter j and l letters k, the limit is 1 − (1+t)(a+1)/(1+(a+1)²+t(a+2)²). It tends to one as a grows. The label j occurs in these addresses, so the two norms are different.

For two labels the Gram determinant of every face equals its value 1 + 2t for the root. With D for the inner product of the two vertices the gap is √(D²+1+2t) − D, which decreases as D grows. The root has D = t. The central child exchanges the two vectors, so it does not change D, and a corner child adds to D the squared norm of the vertex that it keeps. The squared norms are at least 1 + t. The two norms are different only if a corner letter occurs, and then D ≥ 1 + 2t. The first corner child has the vertices e(i) + e(j) and e(j) with the squared norms 2 + 4t and 1 + t and D = 1 + 2t, so it attains the maximum. The maximum is smaller than one because (1+t)(2+4t) < (2+2t)².

For fewer than two labels there are no such edges, and G is empty.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/GapSharpness.gap`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/GapSharpness.isLUB_gap_iff`
- Dependency: [D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/IntegralEdgeLaw](IntegralEdgeLaw.md)
