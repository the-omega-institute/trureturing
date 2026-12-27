# Networks of reversible cells and their relabellings

## Abstract

A network of reversible cells is preserved by a relabelling of cells and axes exactly if the axes are turned cyclically, neighbours stay neighbours and all couplings are matched. Isomorphic networks have corresponding symmetries.

The axes of a cell are numbered by $k \in \mathbb{Z}/d$. For $d \geq 1$ there are $d$ axes, and for $d=0$ there is one for every integer. The cell carries two public words $p$ and $n$, the previous one and the present one, with one bit on every axis, and a private word $u$ with one digit from $\{0, 1, 2, 3\}$ on every axis. Bits are added modulo two, and digits are added bit by bit in binary, that is, by exclusive or.

In one tick the present public word becomes the previous one. The new present word is the old previous word, plus an output that the private digits select from the present word, plus a field from outside. The private word turns by a fixed permutation of the digits after a control word has been added to it.

Rules of the form "next equals a function of the present minus the previous" are invertible for every function. This is the standard construction of invertible second-order cellular automata, described by Toffoli and Margolus. Here the function changes from tick to tick, because the private word turns.

In a network the cells are the vertices of a graph. A cell reads the present public words of its neighbours, each through a permutation of the axes that belongs to the pair of cells, and adds them up. This sum is its field.

The question is which changes of names leave the dynamics unchanged. A relabelling may permute the cells and may, at every cell separately, permute the axes. The first theorem of this page answers the question for every network. The second one says that the answer does not depend on the names of the cells.

**Definition 1.1 (Public words).**

$$\begin{aligned}&\forall (d : \mathbb{N}),\;\operatorname{Bits}_{d}=(\mathbb{Z}/2)^{\mathbb{Z}/d}\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/Symmetries.Bits` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

One bit on every axis. For $d=3$ there are the three axes $0$, $1$, $2$. The value $d=0$ gives one axis for every integer.

**Definition 1.2 (Private digits).**

$$\begin{aligned}&\operatorname{Digit}=\mathbb{Z}/2 \times \mathbb{Z}/2\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/Symmetries.Digit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The pair $(a, b)$ stands for the digit $a+2b$. Addition of pairs is the exclusive or of the digits.

**Definition 1.3 (Private words).**

$$\begin{aligned}&\forall (d : \mathbb{N}),\;\operatorname{Word}_{d}=\operatorname{Digit}^{\mathbb{Z}/d}\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/Symmetries.Word` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

One digit on every axis.

**Definition 1.4 (The door of a digit).**

$$\begin{aligned}&\forall (x, y : \mathbb{Z}/2),\;\operatorname{door}_{0}(x, y)=0 \land \operatorname{door}_{1}(x, y)=1\\&\quad \land \operatorname{door}_{2}(x, y)=x \land \operatorname{door}_{3}(x, y)=1-xy\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/Symmetries.door` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each digit selects one function of two bits: the constants $0$ and $1$, the first bit, and the NAND of the two bits.

**Definition 1.5 (The turn of a digit).**

$$\begin{aligned}&\operatorname{rot}(0)=1 \land \operatorname{rot}(1)=3 \land \operatorname{rot}(3)=0 \land \operatorname{rot}(2)=2\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/Symmetries.rot` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Three digits are moved in a cycle and the digit $2$ is fixed.

**Definition 1.6 (The output of a cell).**

$$\begin{aligned}&\forall (d : \mathbb{N})(n : \operatorname{Bits}_{d})(u : \operatorname{Word}_{d})(k : \mathbb{Z}/d),\;\operatorname{F}(n, u)_{k}=\operatorname{door}_{u_{k}}(n_{k+1}, n_{k+2})\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/Symmetries.doors` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The axis $k$ applies the door of its own digit to the bits on the next two axes. The axes therefore are not interchangeable: the output depends on their cyclic order.

**Definition 1.7 (The turn of a private word).**

$$\begin{aligned}&\forall (d : \mathbb{N})(u : \operatorname{Word}_{d})(k : \mathbb{Z}/d),\;\operatorname{R}(u)_{k}=\operatorname{rot}(u_{k})\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/Symmetries.turn` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

All digits are turned at once.

**Definition 1.8 (The states of a cell).**

$$\begin{aligned}&\forall (d : \mathbb{N}),\;\operatorname{Cell}_{d}=\operatorname{Bits}_{d} \times \operatorname{Bits}_{d} \times \operatorname{Word}_{d}\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/Symmetries.Cell` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A state is a triple $(p, n, u)$ of the previous public word, the present public word and the private word.

**Definition 1.9 (One tick of a cell).**

$$\begin{aligned}&\forall (d : \mathbb{N})(S : \operatorname{Perm}(\operatorname{Word}_{d}))(E : \operatorname{Bits}_{d})(\Delta : \operatorname{Word}_{d})(p, n : \operatorname{Bits}_{d})(u : \operatorname{Word}_{d}),\\&\quad \phi_{S, E, \Delta}(p, n, u)=(n,\;p+\operatorname{F}(n, u)+E,\;S(u+\Delta))\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/Symmetries.cell` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Tommaso Toffoli and Norman H. Margolus (1990). *Invertible cellular automata: A review*. DOI: [10.1016/0167-2789(90)90185-R](https://doi.org/10.1016/0167-2789(90)90185-R). URL: <https://people.csail.mit.edu/nhm/ica.pdf>.

*Commentary.*

The permutation $S$ is the turn $\operatorname{R}$ in the networks below. Leaving it open makes it possible to speak of the network whose digits turn the other way. The map is a bijection of the states: from the new state one reads off $n$, then $u$, and then $p$.

**Definition 1.10 (Moving the axes).**

$$\begin{aligned}&\forall (d : \mathbb{N})(A : \operatorname{Type})(\tau : \operatorname{Perm}(\mathbb{Z}/d))(b : \mathbb{Z}/d \to A)(k : \mathbb{Z}/d),\;(\tau b)_{\tau(k)}=b_{k}\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/Symmetries.permute` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The entry on the axis $k$ moves to the axis $\tau(k)$. This applies to words of bits and to words of digits.

**Definition 1.11 (Moving the axes of a state).**

$$\begin{aligned}&\forall (d : \mathbb{N})(\tau : \operatorname{Perm}(\mathbb{Z}/d))(p, n : \operatorname{Bits}_{d})(u : \operatorname{Word}_{d}),\;\tau(p, n, u)=(\tau p, \tau n, \tau u)\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/Symmetries.permuteCell` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The three words are moved together.

**Definition 1.12 (Cyclic rotations of the axes).**

$$\begin{aligned}&\forall (d : \mathbb{N})(a, k : \mathbb{Z}/d),\;\rho_{a}(k)=k+a\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/Symmetries.rotation` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

These permutations keep the cyclic order of the axes.

**Definition 1.13 (Networks).**

$$\begin{aligned}&\forall (d : \mathbb{N})(V : \operatorname{Type}),\\&\quad \operatorname{Net}_{d}(V)=\{(G, s) \mid G \in \operatorname{Graph}(V) \land \operatorname{LocallyFinite}(G) \land s : V \to V \to \operatorname{Perm}(\mathbb{Z}/d)\}\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/Symmetries.Network` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A network consists of a simple graph $G$ on the set $V$ of cells, in which every cell has finitely many neighbours, and of couplings: for every ordered pair of neighbours $(i, j)$ a permutation $s_{ij}$ of the axes. The cell $i$ reads the public word of the cell $j$ through $s_{ij}$. The permutations $s_{ij}$ and $s_{ji}$ may be unrelated. The set $V$ may be infinite. The values $s_{ij}$ for cells that are not neighbours are never used.

The field at the cell $i$ is the following sum over the neighbours $j$ of $i$. Every public word is read through its coupling, and the sum is taken modulo two on every axis.

$$
\begin{aligned}&\forall (d : \mathbb{N})(V : \operatorname{Type})(N : \operatorname{Net}_{d}(V))(\nu : V \to \operatorname{Bits}_{d})(i : V),\;\operatorname{E}_{N, i}(\nu)=\sum_{j \sim i} s_{ij} \nu_{j}\end{aligned}
$$

A world $W$ is a state $W_{i}$ for every cell. Its entries are written $\operatorname{p}(W_{i})$, $\operatorname{n}(W_{i})$ and $\operatorname{u}(W_{i})$. The control $c$ assigns a control word to every cell. In one tick of the network all cells act at the same time and use the present public words of their neighbours.

$$
\begin{aligned}&\forall (d : \mathbb{N})(V : \operatorname{Type})(N : \operatorname{Net}_{d}(V))(S : \operatorname{Perm}(\operatorname{Word}_{d}))(c : V \to \operatorname{Word}_{d}),\\&\forall (W : V \to \operatorname{Cell}_{d})(\nu : V \to \operatorname{Bits}_{d}),\\&\quad (\forall (j : V),\;\nu_{j}=\operatorname{n}(W_{j})) \Rightarrow \forall (i : V),\;\operatorname{tick}_{N, S, c}(W)_{i}=\phi_{S, \operatorname{E}_{N, i}(\nu), c_{i}}(W_{i})\end{aligned}
$$

The tick is a bijection of the worlds, because the present words that enter the field are still visible after the tick, as the previous words.

With the ordinary turn $\operatorname{R}$ of the digits this is the dynamics of the network under the controls $c$.

$$
\begin{aligned}&\forall (d : \mathbb{N})(V : \operatorname{Type})(N : \operatorname{Net}_{d}(V))(c : V \to \operatorname{Word}_{d}),\;\psi_{N, c}=\operatorname{tick}_{N, \operatorname{R}, c}\end{aligned}
$$

**Definition 1.14 (Relabellings).**

$$\begin{aligned}&\forall (d : \mathbb{N})(V : \operatorname{Type}),\;\operatorname{Rel}_{d}(V)=\{(\pi, \tau) \mid \pi \in \operatorname{Perm}(V) \land \tau : V \to \operatorname{Perm}(\mathbb{Z}/d)\}\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/Symmetries.Relabelling` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A relabelling moves the cell $i$ to the place $\pi(i)$ and permutes its axes by $\tau_{i}$. Relabellings are composed one after the other, $(\pi, \tau)(\pi', \tau')=(\pi\pi', i \mapsto \tau_{\pi'(i)}\tau_{i}')$, and form a group.

A relabelling acts on worlds. The state of the cell $i$ appears at the place $\pi(i)$ with its axes permuted.

$$
\begin{aligned}&\forall (d : \mathbb{N})(V : \operatorname{Type})(g=(\pi, \tau) : \operatorname{Rel}_{d}(V))(W : V \to \operatorname{Cell}_{d})(i : V),\;(gW)_{\pi(i)}=\tau_{i} W_{i}\end{aligned}
$$

Controls, and public words of all cells, are relabelled in the same way.

$$
\begin{aligned}&\forall (d : \mathbb{N})(V : \operatorname{Type})(g=(\pi, \tau) : \operatorname{Rel}_{d}(V))(A : \operatorname{Type})(c : V \to \mathbb{Z}/d \to A)(i : V),\\&\quad (gc)_{\pi(i)}=\tau_{i} c_{i}\end{aligned}
$$

A symmetry of a network is a relabelling that commutes with the tick, for all controls and all worlds, if the controls are relabelled along with the worlds. The symmetries form a subgroup of the relabellings.

$$
\begin{aligned}&\forall (d : \mathbb{N})(V : \operatorname{Type})(N : \operatorname{Net}_{d}(V))(g : \operatorname{Rel}_{d}(V)),\;g \in \operatorname{Sym}(N) \Leftrightarrow\\&\quad \forall (c : V \to \operatorname{Word}_{d})(W : V \to \operatorname{Cell}_{d}),\;g \psi_{N, c}(W)=\psi_{N, gc}(gW)\end{aligned}
$$

**Theorem 1.15 (Which relabellings are symmetries).**

$$\begin{aligned}&\forall (d : \mathbb{N})(V : \operatorname{Type})(N=(G, s) : \operatorname{Net}_{d}(V))(g=(\pi, \tau) : \operatorname{Rel}_{d}(V)),\\&\quad (g \in \operatorname{Sym}(N) \Leftrightarrow (\forall (i : V),\;\exists (a : \mathbb{Z}/d),\;\tau_{i}=\rho_{a})\\&\quad \quad \land (\forall (i, j : V),\;\pi(i) \sim \pi(j) \Leftrightarrow i \sim j)\\&\quad \quad \land \forall (i, j : V),\;i \sim j \Rightarrow \tau_{i} s_{ij} \tau_{j}^{-1}=s_{\pi(i)\pi(j)})\\&\quad \land \forall (c, c' : V \to \operatorname{Word}_{d}),\;(\forall (W : V \to \operatorname{Cell}_{d}),\;g \psi_{N, c}(W)=\psi_{N, c'}(gW))\\&\quad \quad \Leftrightarrow c'=gc \land g \in \operatorname{Sym}(N)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/CellNetworks/Symmetries.mem_symmetries_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A relabelling is a symmetry exactly if three conditions hold. At every cell the axes are turned cyclically. The permutation of the cells is an automorphism of the graph. Every coupling is carried to the coupling of the image pair.

The second part says that nothing is lost by the definition. If a relabelling carries the dynamics under one single choice of controls to the dynamics under some other choice, then it is a symmetry, and the other controls are the relabelled ones. So no relabelling works for some controls only.

The proof tests the equation on special worlds. The private words determine $c'$. A single cell with the digit $2$ on every axis reports the bit on the next axis, so its axes can only be turned cyclically. If all doors are closed, the public words at two neighbouring cells reveal the adjacency and the coupling.

Exchanging two axes at a cell with three axes is never a symmetry, even if the network has only one cell. For couplings by transpositions, however, neighbouring cells may have to turn in opposite directions; see `D5/S3/ObserverMemory/CellNetworks/HiddenRotations.exists_hidden_symmetry_iff`.

**Definition 1.16 (Carrying relabellings over).**

$$\begin{aligned}&\forall (d : \mathbb{N})(V, V' : \operatorname{Type})(\varphi : \operatorname{Bijection}(V, V'))(g=(\pi, \tau) : \operatorname{Rel}_{d}(V)),\\&\quad \varphi_{*}(g)=(\varphi \pi \varphi^{-1},\;j \mapsto \tau_{\varphi^{-1}(j)})\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/Symmetries.transport` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A bijection $\varphi$ between two sets of cells turns a relabelling of the first into one of the second. This is an isomorphism of the groups of relabellings.

**Theorem 1.17 (Isomorphic networks have corresponding symmetries).**

$$\begin{aligned}&\forall (d : \mathbb{N})(V, V' : \operatorname{Type})(N=(G, s) : \operatorname{Net}_{d}(V))(N'=(G', s') : \operatorname{Net}_{d}(V')),\\&\forall (\varphi : \operatorname{Bijection}(V, V')),\;(\forall (i, j : V),\;\varphi(i) \sim \varphi(j) \Leftrightarrow i \sim j) \Rightarrow\\&\quad (\forall (i, j : V),\;i \sim j \Rightarrow s_{\varphi(i)\varphi(j)}'=s_{ij}) \Rightarrow\\&\quad \forall (g : \operatorname{Rel}_{d}(V)),\;\varphi_{*}(g) \in \operatorname{Sym}(N') \Leftrightarrow g \in \operatorname{Sym}(N)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/CellNetworks/Symmetries.transport_mem_symmetries_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose that $\varphi$ carries neighbours to neighbours, in both directions, and every coupling to the coupling of the image pair. Then $g \mapsto \varphi_{*}(g)$ carries the symmetries of $N$ exactly onto those of $N'$, since the three conditions of `D5/S3/ObserverMemory/CellNetworks/Symmetries.mem_symmetries_iff` are the same for $g$ in $N$ and for $\varphi_{*}(g)$ in $N'$. The set of cells may be infinite.

This is used in `D5/S3/ObserverMemory/CellNetworks/SymmetryCounts.card_symmetries`, where a network is replaced by an isomorphic one that is easier to count.

## References

- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/HiddenRotations.exists_hidden_symmetry_iff`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/Symmetries.Bits`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/Symmetries.Cell`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/Symmetries.Digit`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/Symmetries.Network`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/Symmetries.Relabelling`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/Symmetries.Word`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/Symmetries.cell`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/Symmetries.door`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/Symmetries.doors`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/Symmetries.mem_symmetries_iff`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/Symmetries.mem_symmetries_iff`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/Symmetries.permute`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/Symmetries.permuteCell`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/Symmetries.rot`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/Symmetries.rotation`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/Symmetries.transport`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/Symmetries.transport_mem_symmetries_iff`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/Symmetries.turn`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/SymmetryCounts.card_symmetries`
