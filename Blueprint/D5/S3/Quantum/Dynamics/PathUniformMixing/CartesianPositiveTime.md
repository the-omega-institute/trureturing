# Product barycenters on a common positive-time orbit

## Abstract

A dense common positive-time orbit realizes the two marginal means and every cross product exactly.

**Theorem 1.1 (Full-support probability from a stretched law).**

Lean statement: `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianPositiveTime.exists_full_support_of_stretched_finite_law`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianPositiveTime.exists_full_support_of_stretched_finite_law` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a compact topological space with its Borel measurable structure and measurable singletons, let a full-support probability measure give zero mean to a continuous finite-dimensional real moment map. Suppose a finite probability law gives mean λ times a target, with λ > 1. Mix the finite law with weight 1/λ and the zero-mean law with weight 1−1/λ. The result has the prescribed target mean and positive mass on every nonempty open set.

**Definition 1.2 (Marginal and cross coordinates).**

Lean statement: `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianPositiveTime.coordinates`

*Formalization.* `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianPositiveTime.coordinates` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For coordinate sets I and J, concatenate the two marginal vectors and the I × J vector of all coordinate products.

**Theorem 1.3 (An exact law at finitely many common positive times).**

$$\begin{aligned}\operatorname{Compact}\left(X\right) \land \operatorname{Compact}\left(Y\right) \land \operatorname{Borel}\left(X\right) \land \operatorname{Borel}\left(Y\right) \land \operatorname{Borel}\left(X \times Y\right)\\\mu \in \operatorname{Measure}\left(X\right),\quad \nu \in \operatorname{Measure}\left(Y\right),\quad \operatorname{Probability}\left(\mu\right) \land \operatorname{Probability}\left(\nu\right)\\\operatorname{OpenPos}\left(\mu\right) \land \operatorname{OpenPos}\left(\nu\right),\quad \operatorname{Finite}\left(I\right) \land \operatorname{Finite}\left(J\right)\\o: \mathbb{R} \to X \times Y,\quad \operatorname{closure}\left(\{\operatorname{o}\left(t\right) \mid t \in \mathbb{R}, t > 0\}\right) = X \times Y\\f: X \to \mathbb{R}^{I},\quad g: Y \to \mathbb{R}^{J},\quad \operatorname{Continuous}\left(f\right) \land \operatorname{Continuous}\left(g\right)\\\overline{f} = \int \operatorname{f}\left(x\right) d\mu(x),\quad \overline{g} = \int \operatorname{g}\left(y\right) d\nu(y)\\\longrightarrow \exists k \in \mathbb{N}, \exists t, w: \operatorname{Fin}\left(k\right) \to \mathbb{R},\\\quad 1 \leq k \leq \left(\left|I\right| + 1\right) \cdot \left(\left|J\right| + 1\right) \land \operatorname{Injective}\left(t\right)\\\quad \land (\forall \ell \in \operatorname{Fin}\left(k\right), t_{\ell} > 0 \land w_{\ell} > 0) \land \sum_{\ell \in \operatorname{Fin}\left(k\right)} w_{\ell} = 1\\\quad \land \sum_{\ell \in \operatorname{Fin}\left(k\right)} w_{\ell} \cdot \operatorname{C}\left(\operatorname{o}\left(t_{\ell}\right)\right) = (\overline{f}, \overline{g}, (\overline{f}_{i} \overline{g}_{j})_{(i,j) \in I \times J})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianPositiveTime.product_barycenter_positive_time_law` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let X and Y be compact topological spaces, equipped with measurable structures that are Borel on X, Y and their product. The measures μ and ν are probabilities that give positive mass to every nonempty open set. The real-time map o has dense image from the strictly positive times. For continuous real coordinate maps f and g with finite coordinate sets I and J, C is the coordinates map on the disjoint union I ⊕ (J ⊕ (I × J)). Its first two blocks are the marginal vectors, and its third is the vector of their pointwise cross products.

The exact law has at least one atom. Its times are injective and strictly positive, and its strictly positive weights sum to one. The vector identity gives both marginal means and all products of these means in the same order as C.

Center the moment map at that barycenter. The full support of the product probability puts zero in the intrinsic interior of the closed convex hull. Density and invariance of intrinsic interior under convex closure put the barycenter in the convex hull of strictly positive-time values.

An affinely independent positive convex representation uses at most |I|+|J|+|I||J|+1 = (|I|+1)(|J|+1) points. Choose a positive time for each point. Distinct moment points force distinct times.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianPositiveTime.coordinates`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianPositiveTime.exists_full_support_of_stretched_finite_law`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianPositiveTime.product_barycenter_positive_time_law`
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/PositiveOrbitTransfer](PositiveOrbitTransfer.md)
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/PositiveTimeConvexity](PositiveTimeConvexity.md)
