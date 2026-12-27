# A cube whose axes turn in opposite directions

## Abstract

On a cube of eight cells, coupled by two different transpositions and one rotation, exactly one symmetry sends a given cell and axis to a given cell and axis. The axes can be turned in place, but not by the same rotation at all cells.

A cell has three axes, numbered by $\mathbb{Z}/3$, and in a network every cell reads the public words of its neighbours, each through a permutation of the axes. The public word of a cell is the word that it shows to its neighbours. A relabelling moves the cells and permutes the axes at every cell. By `D5/S3/ObserverMemory/CellNetworks/Symmetries.mem_symmetries_iff` it is a symmetry exactly if it turns the axes cyclically, preserves the graph and carries every coupling to the coupling of the image pair. The group of all relabellings of a set $V$ of cells is written $\operatorname{Rel}_{3}(V)$, and the group of the symmetries of a network $N$ is written $\operatorname{Sym}(N)$.

This page works out one example. Eight cells sit at the corners of a cube, so a cell is a point $i=(i_{0}, i_{1}, i_{2})$ with coordinates in $\mathbb{Z}/2$, and neighbours differ in one coordinate. Neighbours in the direction $0$ read each other through the exchange of the axes $0$ and $1$, in the direction $1$ through the exchange of the axes $1$ and $2$, and in the direction $2$ through the cyclic shift of the axes.

**Definition 1.1 (The cells of the cube).**

$$\begin{aligned}&\operatorname{Cube}=(\mathbb{Z}/2)^{3}\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/StaggeredCube.Cube` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

There are eight cells.

**Definition 1.2 (The three couplings).**

$$\begin{aligned}&s_{0}=(0\;1) \land s_{1}=(1\;2) \land \forall (k : \mathbb{Z}/3),\;s_{2}(k)=k+1\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/StaggeredCube.cubeCoupling` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The first two couplings are transpositions of the three axes and the third is a rotation.

**Definition 1.3 (The network).**

$$\begin{aligned}&\operatorname{C}=\operatorname{D}((2, 2, 2), s)\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/StaggeredCube.cubeNetwork` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is the network with these direction couplings, see `D5/S3/ObserverMemory/CellNetworks/DirectionCouplings.directionNetwork`.

**Definition 1.4 (Translations with staggered rotations).**

$$\begin{aligned}&\forall (a : \operatorname{Cube})(b : \mathbb{Z}/3)(i : \operatorname{Cube}),\;\operatorname{g}_{a, b}=(\pi, \tau),\;\pi(i)=i+a \land \tau_{i}=\rho_{(-1)^{i_{0}+i_{1}}b}\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/StaggeredCube.cubeSymmetry` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

All cells are translated by $a$. The axes of the cell $i$ are turned by $b$ if $i_{0}+i_{1}$ is even and by $-b$ if it is odd. Here $\rho_{b}(k)=k+b$.

**Theorem 1.5 (All symmetries of the example).**

$$\begin{aligned}&\forall (g : \operatorname{Rel}_{3}(\operatorname{Cube})),\;g \in \operatorname{Sym}(\operatorname{C}) \Leftrightarrow \exists (a : \operatorname{Cube})(b : \mathbb{Z}/3),\;g=\operatorname{g}_{a, b}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/CellNetworks/StaggeredCube.mem_cubeNetwork_symmetries_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every symmetry is a translation combined with a staggered rotation.

By `D5/S3/ObserverMemory/CellNetworks/DirectionCouplings.mem_symmetries_iff_affine` it remains to see that no permutation of the three directions other than the identity is compatible. The direction $2$ is the only one with a rotation. The directions $0$ and $1$ cannot be exchanged, because $s_{1}=\rho_{\delta}s_{0}$ and $s_{0}=\rho_{\delta}s_{1}$ would give $2\delta=0$ and hence $s_{0}=s_{1}$.

**Theorem 1.6 (One symmetry for every pair of places).**

$$\begin{aligned}&\forall (i, j : \operatorname{Cube})(k, l : \mathbb{Z}/3),\;\exists! g=(\pi, \tau) \in \operatorname{Sym}(\operatorname{C}),\;\pi(i)=j \land \tau_{i}(k)=l\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/CellNetworks/StaggeredCube.existsUnique_cubeNetwork_symmetry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

There are $8 \cdot 3=24$ pairs of a cell and an axis. For any two of them, exactly one symmetry carries the first to the second. So all cells and all axes look the same, and a symmetry is known as soon as one knows where it moves one axis of one cell. In particular there are exactly $24$ symmetries, one for every pair $(j, l)$ if $i$ and $k$ are fixed.

The symmetry $\operatorname{g}_{a, b}$ carries the cell $i$ to $i+a$, which gives $a=j-i$, and the axis $k$ of the cell $i$ to $k+b$ or $k-b$, which gives $b$.

**Definition 1.7 (A plausible statement).**

$$\begin{aligned}&\operatorname{Claim} \Leftrightarrow \forall (V : \operatorname{Type})(N=(G, s) : \operatorname{Net}_{3}(V)),\;\operatorname{Connected}(G) \Rightarrow\\&\quad (\exists g=(\pi, \tau) \in \operatorname{Sym}(N),\;\pi=1 \land g \neq 1) \Rightarrow \exists (b : \mathbb{Z}/3),\;b \neq 0 \land (1, i \mapsto \rho_{b}) \in \operatorname{Sym}(N)\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/StaggeredCube.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

It says: if the axes of a connected network can be turned in place at all, then they can also be turned by one and the same rotation at every cell.

**Theorem 1.8 (The statement is false).**

$$\begin{aligned}&\neg \operatorname{Claim}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/CellNetworks/StaggeredCube.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the cube above the axes can be turned in place, by $\operatorname{g}_{0, b}$ with $b \neq 0$. The cells with even $i_{0}+i_{1}$ turn one way and the others turn the opposite way. A rotation by the same $b \neq 0$ everywhere is not a symmetry, because the couplings in the directions $0$ and $1$ are transpositions; see `D5/S3/ObserverMemory/CellNetworks/HiddenRotations.uniform_rotation_mem_symmetries_iff`.

This criterion already gives a smaller counterexample, two cells joined by one transposition. The cube shows more: the statement fails even in a network in which every cell and every axis looks the same.

## References

- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/DirectionCouplings.directionNetwork`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/DirectionCouplings.mem_symmetries_iff_affine`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/HiddenRotations.uniform_rotation_mem_symmetries_iff`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/StaggeredCube.Cube`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/StaggeredCube.claim`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/StaggeredCube.cubeCoupling`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/StaggeredCube.cubeNetwork`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/StaggeredCube.cubeSymmetry`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/StaggeredCube.existsUnique_cubeNetwork_symmetry`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/StaggeredCube.mem_cubeNetwork_symmetries_iff`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/StaggeredCube.result`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/Symmetries.mem_symmetries_iff`
- Dependency: [D5/S3/ObserverMemory/CellNetworks/DirectionCouplings](DirectionCouplings.md)
