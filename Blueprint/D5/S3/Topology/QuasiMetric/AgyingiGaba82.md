# Exact transfinite Kleene stages in asymmetric cubes

## Abstract

An asymmetric cube realizes every ordinal as a first fixed stage.

**Definition 1.1 (The unit interval).**

$$\operatorname{UnitI} := \operatorname{Set.Icc}\left((0: \mathbb{R}), 1\right)$$

*Formalization.* `D5/S3/Topology/QuasiMetric/AgyingiGaba82.UnitI` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Collins Amburo Agyingi and Yaé Ulrich Gaba (2026). *Smyth completeness and nonexpansive iteration in q-hyperconvex T0-quasi-metric spaces*. URL: <https://arxiv.org/html/2611.32417v1#S8.Thmtheorem2>.

*Commentary.*

The closed real interval is used as a subtype, with bottom zero and top one.

**Definition 1.2 (Ordinal coordinates).**

$$\forall (\alpha: \mathrm{Ordinal}^{u}), \operatorname{Index}\left(\alpha\right) := \operatorname{Set.Iio}\left(\alpha\right)$$

*Formalization.* `D5/S3/Topology/QuasiMetric/AgyingiGaba82.Index` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Collins Amburo Agyingi and Yaé Ulrich Gaba (2026). *Smyth completeness and nonexpansive iteration in q-hyperconvex T0-quasi-metric spaces*. URL: <https://arxiv.org/html/2611.32417v1#S8.Thmtheorem2>.

*Commentary.*

The coordinates are the ordinal subtype strictly below alpha.

**Definition 1.3 (The interval cube).**

$$\forall (K: \mathrm{Type}^{u}), \operatorname{Cube}\left(K\right) := K\to \operatorname{UnitI}$$

*Formalization.* `D5/S3/Topology/QuasiMetric/AgyingiGaba82.Cube` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Collins Amburo Agyingi and Yaé Ulrich Gaba (2026). *Smyth completeness and nonexpansive iteration in q-hyperconvex T0-quasi-metric spaces*. URL: <https://arxiv.org/html/2611.32417v1#S8.Thmtheorem2>.

*Commentary.*

The cube consists of all functions from K into UnitI, with the complete pointwise order.

**Definition 1.4 (The asymmetric distance).**

$$\forall (K: \mathrm{Type}^{u}) (x,y: \operatorname{Cube}\left(K\right)), (\operatorname{d}\left(x, y\right): \mathbb{R}) := \operatorname{sSup}\left(\operatorname{insert}\left(0, \operatorname{Set.range}\left(\lambda (i: K), \max((x\left(i\right): \mathbb{R}) - (y\left(i\right): \mathbb{R}), 0)\right)\right)\right)$$

*Formalization.* `D5/S3/Topology/QuasiMetric/AgyingiGaba82.d` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Collins Amburo Agyingi and Yaé Ulrich Gaba (2026). *Smyth completeness and nonexpansive iteration in q-hyperconvex T0-quasi-metric spaces*. URL: <https://arxiv.org/html/2611.32417v1#S8.Thmtheorem2>.

*Commentary.*

The distance takes the real supremum of the coordinatewise positive parts, with zero adjoined. The same formula gives zero when the coordinate type is empty.

**Definition 1.5 (The predecessor step).**

$$\forall (\alpha: \mathrm{Ordinal}^{u}) (x: \operatorname{Cube}\left(\operatorname{Index}\left(\alpha\right)\right)) (\beta: \operatorname{Index}\left(\alpha\right)), \operatorname{step}\left(\alpha, x\right)\left(\beta\right) := \operatorname{inf}_{\gamma: \{(\gamma: \operatorname{Index}\left(\alpha\right)) \mid \operatorname{val}\left(\gamma\right)<\operatorname{val}\left(\beta\right)\}} x\left(\operatorname{val}\left(\gamma\right)\right)$$

*Formalization.* `D5/S3/Topology/QuasiMetric/AgyingiGaba82.step` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Collins Amburo Agyingi and Yaé Ulrich Gaba (2026). *Smyth completeness and nonexpansive iteration in q-hyperconvex T0-quasi-metric spaces*. URL: <https://arxiv.org/html/2611.32417v1#S8.Thmtheorem2>.

*Commentary.*

At each coordinate, step takes the infimum in UnitI of the values at all strict predecessors. The empty infimum is one. The function val projects a subtype element to its underlying value.

**Definition 1.6 (The transfinite orbit).**

$$\forall (\alpha,j: \mathrm{Ordinal}^{u}), (\operatorname{orbit}\left(\alpha, j\right): \operatorname{Cube}\left(\operatorname{Index}\left(\alpha\right)\right)) := \operatorname{transfiniteIterate}\left(\operatorname{step}\left(\alpha\right), j, \perp\right)$$

*Formalization.* `D5/S3/Topology/QuasiMetric/AgyingiGaba82.orbit` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Collins Amburo Agyingi and Yaé Ulrich Gaba (2026). *Smyth completeness and nonexpansive iteration in q-hyperconvex T0-quasi-metric spaces*. URL: <https://arxiv.org/html/2611.32417v1#S8.Thmtheorem2>.

*Commentary.*

The Mathlib transfinite iteration applies step at each successor and starts at the cube bottom, the all-zero function.

**Theorem 1.7 (Every ordinal occurs as the first fixed stage).**

$$\forall (\alpha: \mathrm{Ordinal}^{u}), (\begin{aligned}&(\forall (x,y: \operatorname{Cube}\left(\operatorname{Index}\left(\alpha\right)\right)), 0\leq \operatorname{d}\left(x, y\right)\land \operatorname{d}\left(x, y\right)\leq 1\land(\operatorname{d}\left(x, y\right)=0\iff x\leq y))\\&\land(\forall (x: \operatorname{Cube}\left(\operatorname{Index}\left(\alpha\right)\right)), \operatorname{d}\left(x, x\right) = 0)\\&\land(\forall (x,y,z: \operatorname{Cube}\left(\operatorname{Index}\left(\alpha\right)\right)), \operatorname{d}\left(x, z\right)\leq \operatorname{d}\left(x, y\right) + \operatorname{d}\left(y, z\right))\\&\land(\forall (x,y: \operatorname{Cube}\left(\operatorname{Index}\left(\alpha\right)\right)), \operatorname{d}\left(x, y\right)=0\longrightarrow \operatorname{d}\left(y, x\right)=0\longrightarrow x=y)\\&\land (\begin{aligned}&\forall (J: \mathrm{Type}^{v}) (x: J\to \operatorname{Cube}\left(\operatorname{Index}\left(\alpha\right)\right)) (r,s: J\to \mathbb{R}),\\&\quad(\forall (j: J), 0\leq r\left(j\right))\longrightarrow(\forall (j: J), 0\leq s\left(j\right))\longrightarrow(\forall (j,k: J), \operatorname{d}\left(x\left(j\right), x\left(k\right)\right)\leq r\left(j\right) + s\left(k\right))\\&\quad\longrightarrow\exists (z: \operatorname{Cube}\left(\operatorname{Index}\left(\alpha\right)\right)), \forall (j: J), \operatorname{d}\left(x\left(j\right), z\right)\leq r\left(j\right)\land \operatorname{d}\left(z, x\left(j\right)\right)\leq s\left(j\right)\end{aligned})\\&\land(\forall (x,y: \operatorname{Cube}\left(\operatorname{Index}\left(\alpha\right)\right)), \operatorname{d}\left(\operatorname{step}\left(\alpha, x\right), \operatorname{step}\left(\alpha, y\right)\right)\leq \operatorname{d}\left(x, y\right))\\&\land \operatorname{orbit}\left(\alpha, 0\right) = \perp\\&\land(\forall (j: \mathrm{Ordinal}^{u}), \operatorname{orbit}\left(\alpha, \operatorname{Order.succ}\left(j\right)\right) = \operatorname{step}\left(\alpha, \operatorname{orbit}\left(\alpha, j\right)\right))\\&\land(\forall (j: \mathrm{Ordinal}^{u}), \operatorname{Order.IsSuccLimit}\left(j\right)\longrightarrow \operatorname{orbit}\left(\alpha, j\right)=\operatorname{sup}_{k: \operatorname{Set.Iio}\left(j\right)} \operatorname{orbit}\left(\alpha, \operatorname{val}\left(k\right)\right))\\&\land(\forall (j: \mathrm{Ordinal}^{u}), (\operatorname{step}\left(\alpha, \operatorname{orbit}\left(\alpha, j\right)\right)=\operatorname{orbit}\left(\alpha, j\right)\iff \alpha\leq j))\\&\land(\forall (j: \mathrm{Ordinal}^{u}) (\beta: \operatorname{Index}\left(\alpha\right)), (\operatorname{orbit}\left(\alpha, j\right)\left(\beta\right): \mathbb{R}) = \operatorname{if} \operatorname{val}\left(\beta\right)<j \operatorname{then} 1 \operatorname{else} 0)\end{aligned})$$

*Proof.* Machine-checked in Lean as `D5/S3/Topology/QuasiMetric/AgyingiGaba82.problem8_2` (`✓ std3`). ∎

*Resolves.* `Problems/agyingi-gaba-2026-problem-8-2` (proved) by `D5/S3/Topology/QuasiMetric/AgyingiGaba82.problem8_2`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"agyingi-gaba-2026-problem-8-2","declaration_gid":"D5/S3/Topology/QuasiMetric/AgyingiGaba82.problem8_2","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Collins Amburo Agyingi and Yaé Ulrich Gaba (2026). *Smyth completeness and nonexpansive iteration in q-hyperconvex T0-quasi-metric spaces*. URL: <https://arxiv.org/html/2611.32417v1#S8.Thmtheorem2>.

*Commentary.*

For every ordinal alpha in universe u, the complete coordinatewise order on Cube(Index(alpha)) is the specialization order given by d(x,y) = 0. The ball intersection clause uses an arbitrary index type J in an independent universe v and real forward and backward radii.

For the ball intersection, take the coordinatewise supremum of the centers minus the forward radii, with zero adjoined. The compatibility in the reverse index order supplies the upper bound from each backward radius. For nonexpansiveness, the positive part of the predecessor infimum of x minus d(x,y) is a lower bound for all the corresponding predecessor coordinates of y.

The orbit is the indicator of the initial segment below its stage. At a successor, coordinate j changes from zero to one whenever j is below alpha. At a nonzero limit, each earlier coordinate already appeared at a smaller successor. At and after alpha the orbit is the all-one function. For alpha zero the empty cube is a singleton and its sole point is fixed at stage zero.

## References

- Truth anchor: `D5/S3/Topology/QuasiMetric/AgyingiGaba82.Cube`
- Truth anchor: `D5/S3/Topology/QuasiMetric/AgyingiGaba82.Index`
- Truth anchor: `D5/S3/Topology/QuasiMetric/AgyingiGaba82.UnitI`
- Truth anchor: `D5/S3/Topology/QuasiMetric/AgyingiGaba82.d`
- Truth anchor: `D5/S3/Topology/QuasiMetric/AgyingiGaba82.orbit`
- Truth anchor: `D5/S3/Topology/QuasiMetric/AgyingiGaba82.problem8_2`
- Truth anchor: `D5/S3/Topology/QuasiMetric/AgyingiGaba82.step`
