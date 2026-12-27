# Growth at two scales

## Abstract

Growing for t steps at the coarse scale agrees with growing for 2t steps at the fine scale exactly when a distance identity holds; this is so for sets of whole octants, but it fails between layers of general towers.

Take the box $\{0, 1, 2, 3\}^{d}$ of $4^{d}$ voxels. It consists of $2^{d}$ octants, each with $2^{d}$ voxels. One octant serves as a window: it has as many voxels as the box has octants, so each of its voxels can stand for an octant. A set of voxels grows if in each step all neighbours along the coordinate axes are added.

One step at the coarse scale covers twice the distance. It is therefore natural to compare $t$ steps of growth in the window with $2t$ steps of growth among the octants. This page determines exactly when the two agree.

**Definition 1.1 (The distance in the box).**

$$\begin{aligned}&\forall (d : \mathbb{N}),\;\forall x \in \{0, 1, 2, 3\}^{d},\;\forall y \in \{0, 1, 2, 3\}^{d},\;\operatorname{dist}(x, y)=\sum_{i=1}^{d} \lvert x_{i}-y_{i} \rvert\end{aligned}$$

*Formalization.* `D5/S3/ConceptDynamics/Coding/NestedTowers/ScaleLaw.boxDist` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is the least number of steps along the coordinate axes from $x$ to $y$.

**Definition 1.2 (One step of growth).**

$$\begin{aligned}&\forall (d : \mathbb{N}),\;\forall S \subseteq \{0, 1, 2, 3\}^{d},\;\operatorname{N}(S)=\{u \in \{0, 1, 2, 3\}^{d} \mid \exists s \in S,\;\operatorname{dist}(s, u) \leq 1\}\end{aligned}$$

*Formalization.* `D5/S3/ConceptDynamics/Coding/NestedTowers/ScaleLaw.expand` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The set $\operatorname{N}(S)$ consists of $S$ and its neighbours. The iterate $\operatorname{N}^{t}(S)$ is the set after $t$ steps.

**Definition 1.3 (The distance from a set).**

$$\begin{aligned}&\forall (d : \mathbb{N}),\;\forall S \subseteq \{0, 1, 2, 3\}^{d},\;\forall u \in \{0, 1, 2, 3\}^{d},\;\operatorname{dist}(S, u)=\operatorname{inf}\{\operatorname{dist}(s, u) \mid s \in S\} \in \mathbb{N} \cup \{\infty\}\end{aligned}$$

*Formalization.* `D5/S3/ConceptDynamics/Coding/NestedTowers/ScaleLaw.distTo` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The infimum of the empty set is $\infty$.

**Definition 1.4 (The voxels of an octant).**

$$\begin{aligned}&\forall (d : \mathbb{N}),\;\forall J \in \{0, 1\}^{d},\;\forall v \in \{0, 1\}^{d},\;\operatorname{v}(J, v)=(2J_{i}+v_{i})_{1 \leq i \leq d} \in \{0, 1, 2, 3\}^{d}\end{aligned}$$

*Formalization.* `D5/S3/ConceptDynamics/Coding/NestedTowers/ScaleLaw.voxel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The vector $J$ selects the octant and $v$ the position in it. Every voxel is obtained exactly once.

**Definition 1.5 (Octants).**

$$\begin{aligned}&\forall (d : \mathbb{N}),\;\forall J \in \{0, 1\}^{d},\;\operatorname{Oct}(J)=\{\operatorname{v}(J, v) \mid v \in \{0, 1\}^{d}\}\end{aligned}$$

*Formalization.* `D5/S3/ConceptDynamics/Coding/NestedTowers/ScaleLaw.oct` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An octant is a small box with side length two.

**Definition 1.6 (The window voxel of an octant).**

$$\begin{aligned}&\forall (d : \mathbb{N}),\;\forall J \in \{0, 1\}^{d},\;\operatorname{v}_{J}=(2+J_{i})_{1 \leq i \leq d}\end{aligned}$$

*Formalization.* `D5/S3/ConceptDynamics/Coding/NestedTowers/ScaleLaw.windowVoxel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The window is the octant of the vector with all entries one, and $\operatorname{v}_{J}$ is the voxel of the window that stands for the octant $J$.

**Definition 1.7 (The occupied voxels of a tile).**

$$\begin{aligned}&\forall (d : \mathbb{N})(t : \{0, 1\}^{d} \to \{0, 1\}^{d} \to \{0, 1\}),\;\operatorname{ones}(t)=\{\operatorname{v}(J, v) \mid J, v \in \{0, 1\}^{d},\;t(J, v)=1\}\end{aligned}$$

*Formalization.* `D5/S3/ConceptDynamics/Coding/NestedTowers/ScaleLaw.ones` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The row $J$ of the tile lists the voxels of the octant $J$.

**Definition 1.8 (Half a distance, rounded up).**

$$\begin{aligned}&(\forall (n : \mathbb{N}),\;\operatorname{h}(n)=\lfloor (n+1)/2 \rfloor) \land \operatorname{h}(\infty)=\infty\end{aligned}$$

*Formalization.* `D5/S3/ConceptDynamics/Coding/NestedTowers/ScaleLaw.ceilHalf` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a natural number $n$ this is the least integer that is at least $n/2$.

**Theorem 1.9 (The scale law is a distance identity).**

$$\begin{aligned}&\forall (d : \mathbb{N}),\\&\quad (\forall (S, S' : \operatorname{Set}(\{0, 1, 2, 3\}^{d})),\\&\quad \quad (\forall (t : \mathbb{N}),\;\forall J \in \{0, 1\}^{d},\;(\operatorname{v}_{J} \in \operatorname{N}^{t}(S) \Leftrightarrow \operatorname{Oct}(J) \subseteq \operatorname{N}^{2t}(S')))\\&\quad \quad \Leftrightarrow \forall J \in \{0, 1\}^{d},\;\operatorname{dist}(S, \operatorname{v}_{J})=\operatorname{h}(\max \{\operatorname{dist}(S', u) \mid u \in \operatorname{Oct}(J)\}))\\&\quad \land \forall W \subseteq \{0, 1\}^{d},\;\forall (t : \mathbb{N}),\;\forall J \in \{0, 1\}^{d},\\&\quad \quad \operatorname{v}_{J} \in \operatorname{N}^{t}(\{\operatorname{v}_{K} \mid K \in W\}) \Leftrightarrow \operatorname{Oct}(J) \subseteq \operatorname{N}^{2t}(\{u \mid \exists K \in W,\;u \in \operatorname{Oct}(K)\})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/NestedTowers/ScaleLaw.scale_law_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The set $S$ lives at the coarse scale and $S'$ at the fine scale. The law says that a window voxel is reached after $t$ steps exactly when its whole octant is covered after $2t$ steps. It holds for all times and all octants exactly when the distance to each window voxel is half the largest distance to a voxel of the corresponding octant, rounded up.

The second part gives the natural case in which the law holds. If the fine set is a union of octants and the coarse set consists of their window voxels, then the two growths agree at all times.

A voxel lies in $\operatorname{N}^{t}(S)$ exactly when its distance from $S$ is at most $t$, because any two voxels of the box are joined by a shortest path inside the box. So the law compares two thresholds for every $t$, which is the distance identity. For whole octants the largest distance from $\operatorname{Oct}(K)$ to a voxel of $\operatorname{Oct}(J)$ is twice the number of coordinates in which $J$ and $K$ differ, and the distance of their window voxels is that number.

**Theorem 1.10 (The scale law between layers of towers).**

$$\begin{aligned}&\forall (d : \mathbb{N})(i_{0} : \{0, 1\}^{d})(q : (\{0, 1\}^{d} \to \{0, 1\}) \to \{0, 1\}),\;1 \leq d \Rightarrow i_{0}=(1, ..., 1) \Rightarrow q=\operatorname{allEq}_{1} \Rightarrow\\&\quad (\exists (w : \mathbb{Z} \to \{0, 1\}^{d} \to \{0, 1\}^{d} \to \{0, 1\}),\;\operatorname{Tower}_{i_{0}, q}(w) \land \exists (k : \mathbb{Z})(t : \mathbb{N}),\;\exists J \in \{0, 1\}^{d},\\&\quad \quad \neg (\operatorname{v}_{J} \in \operatorname{N}^{t}(\operatorname{ones}(w_{k})) \Leftrightarrow \operatorname{Oct}(J) \subseteq \operatorname{N}^{2t}(\operatorname{ones}(w_{k-1}))))\\&\quad \land (\forall (w : \mathbb{Z} \to \{0, 1\}^{d} \to \{0, 1\}^{d} \to \{0, 1\}),\;w=0 \Rightarrow \operatorname{Tower}_{i_{0}, q}(w))\\&\quad \land \forall (w : \mathbb{Z} \to \{0, 1\}^{d} \to \{0, 1\}^{d} \to \{0, 1\}),\;(\forall (k : \mathbb{Z}),\;\exists W \subseteq \{0, 1\}^{d},\\&\quad \quad \operatorname{ones}(w_{k-1})=\{u \mid \exists K \in W,\;u \in \operatorname{Oct}(K)\} \land \operatorname{ones}(w_{k})=\{\operatorname{v}_{K} \mid K \in W\}) \Leftrightarrow w=0\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/NestedTowers/ScaleLaw.scale_law_along_towers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A tower $w$ is a bi-infinite sequence of tiles whose row $i_{0}$, the window, records the octants of the layer below that are completely occupied: $w_{k+1}(i_{0}, J)=1$ exactly when $w_{k}(J, v)=1$ for all $v$. This is the condition $\operatorname{Tower}_{i_{0}, q}(w)$ for the readout AND. The symbol $w=0$ denotes the tower without occupied voxels.

In every dimension $d \geq 1$ some tower violates the scale law between two neighbouring layers. The favourable case of the previous theorem, in which each layer consists of whole octants and the next layer of their window voxels, occurs in all layers at once only for the empty tower.

For the first part, occupy all voxels but one of the octant $J=(0, ..., 0)$ in a single layer, and nothing else. No octant is complete, so the next layer is empty and stays empty when it grows, whereas the octant is covered after two steps. For the last part, suppose the layer $k$ consists of the window voxels of the octants in $W$ and is itself a union of octants. It then lies in the window, so it is empty or equal to the window. If it is the window, the layer $k+1$ is one voxel, which is not a union of octants.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/ScaleLaw.boxDist`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/ScaleLaw.ceilHalf`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/ScaleLaw.distTo`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/ScaleLaw.expand`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/ScaleLaw.oct`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/ScaleLaw.ones`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/ScaleLaw.scale_law_along_towers`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/ScaleLaw.scale_law_iff`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/ScaleLaw.voxel`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/ScaleLaw.windowVoxel`
- Dependency: [D5/S3/ConceptDynamics/Coding/NestedTowers/UniversalReadouts](UniversalReadouts.md)
