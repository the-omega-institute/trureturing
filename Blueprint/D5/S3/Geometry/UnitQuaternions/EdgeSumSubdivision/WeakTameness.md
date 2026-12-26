# Weak tameness does not imply tameness

## Abstract

Three linearly independent vectors with nonnegative inner products can satisfy the condition on long edges although one of their edges is neither a mirror edge nor a cone edge.

The bound on the gaps of all iterated edge-sum children is proved for weakly tame tuples, where only the edges of squared length greater than two are restricted. The description of the edges with gap one is proved for tame tuples, where every edge is a mirror edge or a cone edge and all inner products are nonnegative.

**Definition 1.1 (The implication in question).**

$$\begin{aligned}\operatorname{claim} \iff\\\forall v: \operatorname{Fin}\left(3\right) \to \operatorname{EuclideanSpace}\left(\mathbb{R}, \operatorname{Fin}\left(3\right)\right), \\\operatorname{LinearIndependent}\left(\mathbb{R}, v\right) \Rightarrow \left((\forall i \in \operatorname{Fin}\left(3\right),\; \forall j \in \operatorname{Fin}\left(3\right),\; 0 \le \langle v\left(i\right), v\left(j\right)\rangle) \Rightarrow \left(\operatorname{WeaklyTame}\left(v\right) \Rightarrow \operatorname{Tame}\left(v\right)\right)\right)\end{aligned}$$

*Formalization.* `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/WeakTameness.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The assertion states that for three linearly independent vectors in Euclidean three-space with nonnegative inner products the condition on the edges of squared length greater than two already forces each edge to be a mirror edge or a cone edge. The sign condition is part of the assertion because tame tuples satisfy it by definition and weakly tame tuples need not.

**Theorem 1.2 (Weak tameness is strictly weaker).**

$$\neg \operatorname{claim}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/WeakTameness.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take the vectors (1,0,0), (0,1,0) and (3/5,3/10,1/10). They are linearly independent and have nonnegative inner products. The squared lengths of their three edges are 2, 13/50 and 43/50, so there is no edge of squared length greater than two and the triple is weakly tame. The difference d = (1,−1,0) of the first two vectors has the inner product 3/10 with the third vector, so the edge is not a mirror edge. It has the inner products 1 and −1 with the first two vectors, so neither the cone of d nor the cone of −d contains the triple, and the edge is not a cone edge.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/WeakTameness.claim`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/WeakTameness.result`
- Dependency: [D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/GapLaw](GapLaw.md)
