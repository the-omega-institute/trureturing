# Counting the symmetries on products of cycles

## Abstract

A direction of length four can be split into two directions of length two, which determines the number of symmetries of every direction coupling on a finite product of cycles.

A cell has three axes, numbered by $\mathbb{Z}/3$, and in a network every cell reads the public words of its neighbours, each through a permutation of the axes. The public word of a cell is the word that it shows to its neighbours. A relabelling moves the cells and permutes the axes at every cell. By `D5/S3/ObserverMemory/CellNetworks/Symmetries.mem_symmetries_iff` it is a symmetry exactly if it turns the axes cyclically, preserves the graph and carries every coupling to the coupling of the image pair. The group of all relabellings of a set $V$ of cells is written $\operatorname{Rel}_{3}(V)$, and the group of the symmetries of a network $N$ is written $\operatorname{Sym}(N)$.

Let $I$ be a set of directions, and let every direction $e$ have a length $L_{e}$. The points of the product of cycles $\mathbb{T}_{L}$ have a coordinate $x_{e} \in \mathbb{Z}/L_{e}$ for every direction. The length $0$ is allowed and gives the line, because $\mathbb{Z}/0=\mathbb{Z}$. Two points are adjacent if they differ by one step in one direction. All neighbours that differ in the direction $e$ read each other through the same permutation $s_{e}$ of the axes; this network is $\operatorname{D}(L, s)$, see `D5/S3/ObserverMemory/CellNetworks/DirectionCouplings.directionNetwork`.

The symmetries are listed in `D5/S3/ObserverMemory/CellNetworks/DirectionCouplings.mem_symmetries_iff_affine` if a length four does not occur together with another length two or four. All other cases are reduced to this one. Going around a square one passes the corners $00$, $01$, $11$, $10$. This list is the Gray code, and it shows that a cycle of length four is the product of two cycles of length two.

**Definition 1.1 (The lengths after splitting).**

$$\begin{aligned}&\forall (I : \operatorname{Type})(L : I \to \mathbb{N}),\;I'=I \cup \{\overline{e} \mid e \in I \land L_{e}=4\}\\&\quad \land \forall (e : I),\;(L_{e}=4 \Rightarrow L_{e}'=L_{\overline{e}}'=2) \land (L_{e} \neq 4 \Rightarrow L_{e}'=L_{e})\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/SymmetryCounts.splitLength` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Every direction $e$ of length four gets length two and a new partner $\overline{e}$, also of length two. The other directions stay as they are.

**Definition 1.2 (The couplings after splitting).**

$$\begin{aligned}&\forall (I : \operatorname{FiniteType})(L : I \to \mathbb{N})(s : I \to \operatorname{Perm}(\mathbb{Z}/3))(e : I),\;s_{e}'=s_{e} \land (L_{e}=4 \Rightarrow s_{\overline{e}}'=s_{e})\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/SymmetryCounts.splitCoupling` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Both halves carry the old coupling.

**Definition 1.3 (The first bit of the Gray code).**

$$\begin{aligned}&\operatorname{hi}(0)=0 \land \operatorname{hi}(1)=0 \land \operatorname{hi}(2)=1 \land \operatorname{hi}(3)=1\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/SymmetryCounts.grayHi` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The argument is a number modulo four and the value is a bit.

**Definition 1.4 (The second bit of the Gray code).**

$$\begin{aligned}&\operatorname{lo}(0)=0 \land \operatorname{lo}(1)=1 \land \operatorname{lo}(2)=1 \land \operatorname{lo}(3)=0\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/SymmetryCounts.grayLo` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The pairs $(\operatorname{hi}(z), \operatorname{lo}(z))$ for $z=0, 1, 2, 3$ are $00$, $01$, $11$, $10$. From each pair to the next, and from the last to the first, exactly one bit changes.

**Definition 1.5 (The Gray code in every direction of length four).**

$$\begin{aligned}&\forall (I : \operatorname{Type})(L : I \to \mathbb{N})(x : \mathbb{T}_{L})(e : I),\;(L_{e} \neq 4 \Rightarrow \gamma(x)_{e}=x_{e})\\&\quad \land (L_{e}=4 \Rightarrow \gamma(x)_{e}=\operatorname{hi}(x_{e}) \land \gamma(x)_{\overline{e}}=\operatorname{lo}(x_{e}))\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/SymmetryCounts.grayMap` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The point $\gamma(x)$ belongs to $\mathbb{T}_{L'}$. Coordinates in directions of other lengths are copied.

**Definition 1.6 (The Gray code as a bijection).**

$$\begin{aligned}&\forall (I : \operatorname{Type})(L : I \to \mathbb{N}),\;\gamma \in \operatorname{Bijection}(\mathbb{T}_{L}, \mathbb{T}_{L'})\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/SymmetryCounts.gray` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The map $\gamma$ is a bijection, because the four pairs of bits are different and exhaust all possibilities.

**Theorem 1.7 (Splitting is an isomorphism of networks).**

$$\begin{aligned}&\forall (I : \operatorname{FiniteType})(L : I \to \mathbb{N})(s : I \to \operatorname{Perm}(\mathbb{Z}/3)),\\&\quad (\forall (x, y : \mathbb{T}_{L}),\;\gamma(x) \sim \gamma(y) \Leftrightarrow x \sim y)\\&\quad \land \forall (x, y : \mathbb{T}_{L}),\;x \sim y \Rightarrow \ell_{\gamma(x), \gamma(y)}'=\ell_{x, y}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/CellNetworks/SymmetryCounts.gray_isomorphism` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here $\ell$ and $\ell'$ are the couplings of the networks $\operatorname{D}(L, s)$ and $\operatorname{D}(L', s')$. The Gray code preserves adjacency and couplings, for all lengths. One step around the square changes exactly one of the two bits, and every such change is one step.

By `D5/S3/ObserverMemory/CellNetworks/Symmetries.transport_mem_symmetries_iff` the symmetries of the first network therefore correspond to those of the second, by $g \mapsto \gamma_{*}(g)$. No length in $L'$ is $4$. So if no length in $L$ is $1$, the list in `D5/S3/ObserverMemory/CellNetworks/DirectionCouplings.mem_symmetries_iff_affine` applies to the second network.

In particular a network on a cycle of length four has symmetries that exchange the two new directions. They are the reflections of the square in its two diagonals and its two quarter turns.

**Theorem 1.8 (The number of symmetries).**

$$\begin{aligned}&\forall (I : \operatorname{FiniteType})(L : I \to \mathbb{N})(s : I \to \operatorname{Perm}(\mathbb{Z}/3)),\;(\forall (e : I),\;2 \leq L_{e}) \Rightarrow\\&\quad \operatorname{card}(\operatorname{Sym}(\operatorname{D}(L, s)))=(\prod_{e \in I} L_{e}) \cdot 2^{\operatorname{card}\{i \in I' \mid 3 \leq L_{i}'\}} \cdot \operatorname{C} \cdot \operatorname{h},\\&\quad \operatorname{where}\;\operatorname{C}=\operatorname{card}\{P \in \operatorname{Perm}(I') \mid \exists (\delta : \mathbb{Z}/3),\;\operatorname{Compatible}_{L', s'}(P, \delta)\}\\&\quad \land ((\forall (e : I),\;\operatorname{sgn}(s_{e})=-1 \Rightarrow 2 \mid L_{e}) \Rightarrow \operatorname{h}=3)\\&\quad \land (\neg (\forall (e : I),\;\operatorname{sgn}(s_{e})=-1 \Rightarrow 2 \mid L_{e}) \Rightarrow \operatorname{h}=1)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/CellNetworks/SymmetryCounts.card_symmetries` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The factors are the number of translations, one factor two for the reflection of every direction of length at least three after splitting, the number of compatible permutations of the directions after splitting, and the number of hidden symmetries. A direction of length two has no reflection, since $-1=1$ there.

For a cube, that is three directions of length two, the count depends only on the couplings. If the three couplings are the three different transpositions, then multiplying them by a rotation permutes them cyclically, so three permutations of the directions are compatible, and there are $8 \cdot 3 \cdot 3=72$ symmetries. If all three couplings are equal, then all six permutations are compatible, and there are $8 \cdot 6 \cdot 3=144$ symmetries.

The shift $\delta$ is not an additional choice. If some coupling is a transposition, then $P$ determines $\delta$, and otherwise the rotation $\rho_{2\delta}$ at all cells is a hidden symmetry that has been counted already.

## References

- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/DirectionCouplings.directionNetwork`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/DirectionCouplings.mem_symmetries_iff_affine`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/Symmetries.mem_symmetries_iff`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/Symmetries.transport_mem_symmetries_iff`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/SymmetryCounts.card_symmetries`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/SymmetryCounts.gray`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/SymmetryCounts.grayHi`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/SymmetryCounts.grayLo`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/SymmetryCounts.grayMap`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/SymmetryCounts.gray_isomorphism`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/SymmetryCounts.splitCoupling`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/SymmetryCounts.splitLength`
- Dependency: [D5/S3/ObserverMemory/CellNetworks/DirectionCouplings](DirectionCouplings.md)
