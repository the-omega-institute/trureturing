# Exact transfinite Kleene stages in asymmetric cubes

## Abstract

An asymmetric cube realizes every ordinal as a first fixed stage.

**Theorem 1.1 (Every ordinal occurs as the first fixed stage).**

$$\begin{aligned}&\forall x,y \in X, 0\leq \operatorname{d}\left(x, y\right)\leq 1\land (\operatorname{d}\left(x, y\right)=0\iff x\leq y)\\&\forall x, \operatorname{d}\left(x, x\right)=0\quad\forall x,y,z, \operatorname{d}\left(x, z\right)\leq \operatorname{d}\left(x, y\right)+\operatorname{d}\left(y, z\right)\\&\forall x,y, \operatorname{d}\left(x, y\right)=0\land \operatorname{d}\left(y, x\right)=0\longrightarrow x=y\\&\forall J, x:J\to X, r,s:J\to \mathbb{R},\quad(\forall j, 0\leq r_{j}\land 0\leq s_{j})\\&\quad\land (\forall j,k, \operatorname{d}\left(x_{j}, x_{k}\right)\leq r_{j}+s_{k})\longrightarrow \exists z \in X, \forall j, \operatorname{d}\left(x_{j}, z\right)\leq r_{j}\land \operatorname{d}\left(z, x_{j}\right)\leq s_{j}\\&\forall x,y, \operatorname{d}\left(\operatorname{T}\left(x\right), \operatorname{T}\left(y\right)\right)\leq \operatorname{d}\left(x, y\right)\\&a_{0}=b\quad\forall j, a_{j+1}=\operatorname{T}\left(a_{j}\right)\\&\forall \lambda \text{nonzero\ limit}, a_{\lambda}=\operatorname{sup}_{k<\lambda}a_{k}\\&\forall j, \operatorname{T}\left(a_{j}\right)=a_{j}\iff \alpha\leq j\\&\forall j\quad\forall \beta < \alpha, a_{j}(\beta)=\begin{cases}1&\beta<j\\0&j\leq \beta\end{cases}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Topology/QuasiMetric/AgyingiGaba82.problem8_2` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Collins Amburo Agyingi and Yaé Ulrich Gaba (2026). *Smyth completeness and nonexpansive iteration in q-hyperconvex T0-quasi-metric spaces*. URL: <https://arxiv.org/html/2611.32417v1#S8.Thmtheorem2>.

*Commentary.*

Take any set-sized ordinal alpha and write X for the unit interval cube on the ordinals strictly below alpha. The distance d is the supremum of the positive parts of x minus y, with zero adjoined. The order is the complete coordinatewise order and is exactly the specialization order defined by d(x,y) = 0. The variables x, y, z range over X except in the radius clause, where x is a family indexed by an arbitrary set J in an independent universe, and j and k range over J. In the orbit clauses, j and k range over ordinals and beta ranges over coordinates below alpha.

The value of T at a coordinate is the infimum of all predecessor coordinates, with empty infimum one. Write a for the transfinite iteration of T from b, the all-zero function. At a nonzero limit take the supremum of all earlier iterates in the complete order.

For the ball intersection, take the coordinatewise supremum of the centers minus the forward radii, with zero adjoined. The compatibility in the reverse index order supplies the upper bound from each backward radius. For nonexpansiveness, the positive part of the predecessor infimum of x minus d(x,y) is a lower bound for all the corresponding predecessor coordinates of y.

The orbit is the indicator of the initial segment below its stage. At a successor, coordinate j changes from zero to one whenever j is below alpha. At a nonzero limit, each earlier coordinate already appeared at a smaller successor. At and after alpha the orbit is the all-one function. For alpha zero the empty cube is a singleton and its sole point is fixed at stage zero.

## References

- Truth anchor: `D5/S3/Topology/QuasiMetric/AgyingiGaba82.problem8_2`
