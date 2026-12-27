# Networks with one coupling for each direction

## Abstract

On products of cycles and lines with one coupling for each direction, the symmetries that move no cell are listed explicitly. So are all symmetries, unless a length four occurs together with another length two or four.

A cell has three axes, numbered by $\mathbb{Z}/3$, and in a network every cell reads the public words of its neighbours, each through a permutation of the axes. The public word of a cell is the word that it shows to its neighbours. A relabelling moves the cells and permutes the axes at every cell. By `D5/S3/ObserverMemory/CellNetworks/Symmetries.mem_symmetries_iff` it is a symmetry exactly if it turns the axes cyclically, preserves the graph and carries every coupling to the coupling of the image pair. The group of all relabellings of a set $V$ of cells is written $\operatorname{Rel}_{3}(V)$, and the group of the symmetries of a network $N$ is written $\operatorname{Sym}(N)$.

Let $I$ be a set of directions, and let every direction $e$ have a length $L_{e}$. The points of the product of cycles $\mathbb{T}_{L}$ have a coordinate $x_{e} \in \mathbb{Z}/L_{e}$ for every direction. The length $0$ is allowed and gives the line, because $\mathbb{Z}/0=\mathbb{Z}$. Two points are adjacent if they differ by one step in one direction. On this page a cell sits at every point, and there are finitely many directions. All pairs of neighbours that differ in the direction $e$ read each other through the same permutation $s_{e}$ of the three axes.

Turning the axes without moving a cell must reverse its direction across every transposition. Along a cycle of odd length that is coupled by a transposition this is impossible. The theorems below say that nothing else can go wrong, and describe the symmetries that move cells.

**Definition 1.1 (The network of a direction coupling).**

$$\begin{aligned}&\forall (I : \operatorname{FiniteType})(L : I \to \mathbb{N})(s : I \to \operatorname{Perm}(\mathbb{Z}/3)),\;\operatorname{D}(L, s)=(\mathbb{T}_{L}, \sim, \ell)\\&\quad \land \forall (x, y : \mathbb{T}_{L})(e : I),\;\{f \in I \mid x_{f} \neq y_{f}\}=\{e\} \Rightarrow \ell_{x, y}=s_{e}\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/DirectionCouplings.directionNetwork` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Here $\ell_{x, y}$ is the permutation through which the cell $x$ reads the cell $y$. Two cells that differ in the direction $e$ and in no other direction get the coupling $s_{e}$. The values for other pairs of cells are never used.

**Theorem 1.2 (The couplings are well defined).**

$$\begin{aligned}&\forall (I : \operatorname{FiniteType})(L : I \to \mathbb{N})(s : I \to \operatorname{Perm}(\mathbb{Z}/3))(x : \mathbb{T}_{L})(e : I),\;L_{e} \neq 1 \Rightarrow\\&\quad \ell_{x, x+\operatorname{u}_{e}}=s_{e} \land \ell_{x+\operatorname{u}_{e}, x}=s_{e}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/CellNetworks/DirectionCouplings.label_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A step in a direction of length other than $1$ changes exactly this coordinate. So both orders of the pair carry the coupling of that direction, also in a direction of length $2$. The other directions may have any length.

**Definition 1.3 (The sign of a cell).**

$$\begin{aligned}&\forall (I : \operatorname{FiniteType})(L : I \to \mathbb{N})(s : I \to \operatorname{Perm}(\mathbb{Z}/3))(x : \mathbb{T}_{L}),\\&\quad \theta_{s}(x)=\prod_{e \in I} \operatorname{sgn}(s_{e})^{\operatorname{r}(x_{e})}\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/DirectionCouplings.directionSign` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Here $\operatorname{r}(x_{e})$ is the representative between $0$ and $L_{e}-1$ if $L_{e} \geq 1$, and the absolute value if $L_{e}=0$. Only the directions with a transposition contribute. The sign changes with every step in such a direction, except at the place where a cycle of odd length closes.

**Theorem 1.4 (Turning the axes in place).**

$$\begin{aligned}&\forall (I : \operatorname{FiniteType})(L : I \to \mathbb{N})(s : I \to \operatorname{Perm}(\mathbb{Z}/3)),\;(\forall (e : I),\;L_{e} \neq 1) \Rightarrow\\&\quad \forall (g : \operatorname{Rel}_{3}(\mathbb{T}_{L})),\;g \in \operatorname{Hid}(\operatorname{D}(L, s)) \Leftrightarrow \exists (a : \mathbb{Z}/3),\;g=\operatorname{st}_{\theta_{s}}(a)\\&\quad \quad \land (a=0 \lor \forall (e : I),\;\operatorname{sgn}(s_{e})=-1 \Rightarrow 2 \mid L_{e})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/CellNetworks/DirectionCouplings.mem_hiddenSymmetries_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here $\operatorname{Hid}(N)$ is the group of the symmetries of $N$ that move no cell, and $\operatorname{st}_{\theta}(a)$ is the staggered rotation, which moves no cell and turns the axes of the cell $x$ by $\theta(x)a$. So the axes turn by $a$ at cells of sign $1$ and by $-a$ at cells of sign $-1$. If every direction that is coupled by a transposition is a line or a cycle of even length, all three values of $a$ occur. Otherwise only the identity remains.

This is the criterion of `D5/S3/ObserverMemory/CellNetworks/HiddenRotations.exists_hidden_symmetry_iff` on closed walks. In a product of cycles and lines it is enough to go once around every cycle, since $2$ divides $0$ for the lines.

**Definition 1.5 (Compatible permutations of the directions).**

$$\begin{aligned}&\forall (I : \operatorname{FiniteType})(L : I \to \mathbb{N})(s : I \to \operatorname{Perm}(\mathbb{Z}/3))(P : \operatorname{Perm}(I))(\delta : \mathbb{Z}/3),\\&\quad \operatorname{Compatible}(P, \delta) \Leftrightarrow (\forall (e : I),\;L_{P(e)}=L_{e})\\&\quad \quad \land (\forall (e : I),\;\operatorname{sgn}(s_{e})=1 \Rightarrow s_{P(e)}=s_{e})\\&\quad \quad \land \forall (e : I),\;\operatorname{sgn}(s_{e})=-1 \Rightarrow s_{P(e)}=\rho_{\delta}s_{e}\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/DirectionCouplings.IsCompatible` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The permutation keeps the lengths and the couplings that are rotations, and it multiplies all transpositions by one and the same rotation $\rho_{\delta}$, where $\rho_{\delta}(k)=k+\delta$.

**Theorem 1.6 (All symmetries).**

$$\begin{aligned}&\forall (I : \operatorname{FiniteType})(L : I \to \mathbb{N})(s : I \to \operatorname{Perm}(\mathbb{Z}/3)),\;(\forall (e : I),\;L_{e} \neq 1) \Rightarrow\\&\quad (\forall (e, f : I),\;e \neq f \land L_{e}=4 \Rightarrow L_{f} \neq 2 \land L_{f} \neq 4) \Rightarrow\\&\quad \forall (g=(\pi, \tau) : \operatorname{Rel}_{3}(\mathbb{T}_{L})),\;g \in \operatorname{Sym}(\operatorname{D}(L, s)) \Leftrightarrow\\&\quad \exists (P : \operatorname{Perm}(I))(\delta : \mathbb{Z}/3)(\varepsilon : I \to \{1, -1\})(a : \mathbb{T}_{L})(b : \mathbb{Z}/3),\;\operatorname{Compatible}(P, \delta)\\&\quad \quad \land (b=0 \lor \forall (e : I),\;\operatorname{sgn}(s_{e})=-1 \Rightarrow 2 \mid L_{e})\\&\quad \quad \land \pi=\operatorname{A}_{P, \varepsilon, a} \land \forall (x : \mathbb{T}_{L}),\;\tau_{x}=\rho_{2\delta+\theta_{s}(x)b}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/CellNetworks/DirectionCouplings.mem_symmetries_iff_affine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every symmetry is a translation, combined with reflections of single directions, with a compatible permutation of the directions, with the same rotation $\rho_{2\delta}$ at all cells, and with a staggered rotation. The map $\operatorname{A}_{P, \varepsilon, a}$ is defined in `D5/S3/Combinatorics/Graph/CartesianProduct/CycleLineAutomorphisms.affine`.

An automorphism of the graph is affine by `D5/S3/Combinatorics/Graph/CartesianProduct/CycleLineAutomorphisms.automorphism_iff`. The rotations at neighbouring cells are tied by the coupling: across a rotation they agree, and across a transposition their sum is the shift between $s_{e}$ and $s_{P(e)}$. The rotation by $2\delta$ satisfies this, and the remaining freedom is a hidden symmetry.

All translations and all reflections of single directions are symmetries for every choice of the couplings. Only the permutations of the directions and the staggered rotations depend on $s$.

The second condition on the lengths is the one under which the automorphisms of the graph are known. Without it the directions of length four are split first; see `D5/S3/ObserverMemory/CellNetworks/SymmetryCounts.gray_isomorphism`.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CartesianProduct/CycleLineAutomorphisms.affine`
- Truth anchor: `D5/S3/Combinatorics/Graph/CartesianProduct/CycleLineAutomorphisms.automorphism_iff`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/DirectionCouplings.IsCompatible`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/DirectionCouplings.directionNetwork`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/DirectionCouplings.directionSign`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/DirectionCouplings.label_step`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/DirectionCouplings.mem_hiddenSymmetries_iff`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/DirectionCouplings.mem_symmetries_iff_affine`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/HiddenRotations.exists_hidden_symmetry_iff`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/Symmetries.mem_symmetries_iff`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/SymmetryCounts.gray_isomorphism`
- Dependency: [D5/S3/Combinatorics/Graph/CartesianProduct/CycleLineAutomorphisms](../../Combinatorics/Graph/CartesianProduct/CycleLineAutomorphisms.md)
- Dependency: [D5/S3/ObserverMemory/CellNetworks/HiddenRotations](HiddenRotations.md)
