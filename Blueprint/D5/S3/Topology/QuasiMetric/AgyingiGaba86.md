# A fixed complete sublattice can fail ambient q-admissibility

## Abstract

Coordinate swap on the directed unit square refutes the converse in Agyingi–Gaba Problem 8.6.

**Definition 1.1 (The converse about admissibility of a fixed complete sublattice).**

$$Converse \iff (\begin{aligned}\forall {X: \operatorname{Type}_{u}}, \forall {(\operatorname{CompleteLattice}\left(X\right))}, \forall {d: X \times X \to \mathbb{R}}, \\\operatorname{BoundedT0}\left(d\right) \longrightarrow (\forall {x,y \in X}, \operatorname{d}\left(x, y\right)=0 \iff x \leq y) \longrightarrow \\\operatorname{QHyperconvex}\left(d\right) \longrightarrow \forall {f: X \to X}, \\(\forall {x,y \in X}, \operatorname{d}\left(\operatorname{f}\left(x\right), \operatorname{f}\left(y\right)\right) \leq \operatorname{d}\left(x, y\right)) \longrightarrow \\\operatorname{CompleteAmbientSublattice}\left(\operatorname{Fix}\left(f\right)\right) \longrightarrow \operatorname{QAdmissible}\left(d, \operatorname{Fix}\left(f\right)\right)\end{aligned})$$

*Formalization.* `D5/S3/Topology/QuasiMetric/AgyingiGaba86.Converse` (`✓ std3`).

*Citation.* Collins Amburo Agyingi and Yaé Ulrich Gaba (2026). *Smyth completeness and nonexpansive iteration in q-hyperconvex T0-quasi-metric spaces*. URL: <https://arxiv.org/html/2611.32417v1#S8.Thmtheorem2>.

*Commentary.*

The carrier universe u, the hyperconvexity index universe v and the admissibility index universe w are independent. The order is the complete lattice order on X and is identified with the zero relation of d.

BoundedT0 means nonnegativity, zero self-distance, the directed triangle inequality, equality when both directed distances vanish, and one real upper bound for all distances. Fix(f) is the set of x satisfying f(x) = x. CompleteAmbientSublattice requires the ambient supremum and infimum of every subset of Fix(f) to lie in Fix(f), including the empty subset.

A double ball with center c and forward and backward radii r and s consists of the points z with d(c,z) at most r and d(z,c) at most s. QHyperconvex takes arbitrary center families indexed in universe v, with two independent nonnegative real radii r(j) and s(j) at each center. If every ordered pair satisfies d(c(j),c(k)) at most r(j) + s(k), all the double balls meet. QAdmissible means the set equals an intersection of ambient double balls with independently chosen nonnegative real radii and indices in universe w. Both family conventions allow empty index types.

**Theorem 1.2 (The converse fails in the directed unit square).**

$$\neg Converse$$

*Proof.* Machine-checked in Lean as `D5/S3/Topology/QuasiMetric/AgyingiGaba86.problem8_6_converse_false` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Collins Amburo Agyingi and Yaé Ulrich Gaba (2026). *Smyth completeness and nonexpansive iteration in q-hyperconvex T0-quasi-metric spaces*. URL: <https://arxiv.org/html/2611.32417v1#S8.Thmtheorem2>.

*Commentary.*

Use the real unit square of Example 4.9 with the maximum of the positive coordinate differences from x to y. At ordinal two the directed cube in Problem 8.2 gives the metric laws, the coordinatewise specialization order and q-hyperconvexity for arbitrary families. Its coordinate supremum is the maximum of the two entries. The diameter is one, attained from (1,1) to (0,0). The square may be lifted into any carrier universe.

Swapping coordinates preserves the directed distance and fixes precisely the diagonal. On each diagonal subset the two projection images coincide, so its ambient supremum and infimum are diagonal, also for the empty subset. The diagonal has the directed interval distance. Copying the first coordinate into both entries is a nonexpansive retraction onto it, and applying that retraction to a common ball point gives q-hyperconvexity of the diagonal.

Any double ball containing the diagonal contains both opposite corners. Distance from the bottom corner to any z and from z to the top corner is zero. By the triangle inequality, d(c,z) is at most d(c,bottom) and d(z,c) is at most d(top,c). Thus every such ball fills the square. Every candidate intersection contains (0,1), which is outside the diagonal.

## References

- Truth anchor: `D5/S3/Topology/QuasiMetric/AgyingiGaba86.Converse`
- Truth anchor: `D5/S3/Topology/QuasiMetric/AgyingiGaba86.problem8_6_converse_false`
- Dependency: [D5/S3/Topology/QuasiMetric/AgyingiGaba82](AgyingiGaba82.md)
