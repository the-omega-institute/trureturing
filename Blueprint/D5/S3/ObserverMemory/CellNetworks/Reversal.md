# Reversing time in a network of cells

## Abstract

Running a network of cells backwards is the same as turning the private digits the other way. With the original direction of turning and controls that are constant in time, some public histories cannot be run backwards by any world.

The axes of a cell are numbered by $k \in \mathbb{Z}/d$. For $d \geq 1$ there are $d$ axes, and for $d=0$ there is one for every integer. The cell carries two public words $p$ and $n$, the previous one and the present one, with one bit on every axis, and a private word $u$ with one digit from $\{0, 1, 2, 3\}$ on every axis. Bits are added modulo two, and digits are added bit by bit in binary, that is, by exclusive or.

In one tick of a cell the state $(p, n, u)$ becomes $(n,\;p+\operatorname{F}(n, u)+E,\;\operatorname{R}(u+c))$. Here $\operatorname{F}(n, u)$ is the output that the digits select from the present word, $E$ is the field, that is, the sum of the public words of the neighbours read through the couplings, $c$ is a control word, and $\operatorname{R}$ turns every digit by $0 \mapsto 1 \mapsto 3 \mapsto 0$, $2 \mapsto 2$. All this is defined in `D5/S3/ObserverMemory/CellNetworks/Symmetries`. The set of networks with the cells $V$ is written $\operatorname{Net}_{d}(V)$; a network $N=(G, s)$ consists of a graph $G$ on $V$ and of the couplings $s_{ij}$ for neighbours $i \sim j$. A relabelling $g=(\pi, \tau)$ in $\operatorname{Rel}_{d}(V)$ permutes the cells by $\pi$ and, at every cell $i$, the axes by $\tau_{i}$.

For a network $N$ and a public word $\nu_{j}$ at every cell $j$, the field at the cell $i$ is written $\operatorname{E}_{N, i}(\nu)$. A world $W$ is a state for every cell. With a control word $c_{i}$ for every cell, one tick of the network is a map of worlds. It is written $\operatorname{tick}_{N, S, c}$ if the private words turn by the permutation $S$, and $\psi_{N, c}$ if they turn by $\operatorname{R}$ as above. A relabelling $g=(\pi, \tau)$ acts on public words by $(g\nu)_{\pi(i)}=\tau_{i}\nu_{i}$, where $\tau_{i}$ moves the entry on the axis $k$ to the axis $\tau_{i}(k)$.

The tick can be undone. The first theorem says what the undone dynamics looks like. The remaining theorems ask whether an observer who sees only the public words can tell the direction of time.

**Definition 1.1 (The mirror map).**

$$\begin{aligned}&\forall (d : \mathbb{N})(V : \operatorname{Type})(N : \operatorname{Net}_{d}(V))(p, n : V \to \operatorname{Bits}_{d})(u : V \to \operatorname{Word}_{d})(i : V),\\&\quad \operatorname{M}((p_{j}, n_{j}, u_{j})_{j \in V})_{i}=(p_{i}+\operatorname{F}(n_{i}, u_{i})+\operatorname{E}_{N, i}(n),\;n_{i},\;u_{i})\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/Reversal.mirror` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The previous public word is replaced by the word that will follow the present one. In mechanics one reverses the velocities; here one exchanges the past and the future neighbour of the present word.

**Theorem 1.2 (Time reversal is the opposite turn).**

$$\begin{aligned}&\forall (d : \mathbb{N})(V : \operatorname{Type})(N : \operatorname{Net}_{d}(V))(c : V \to \operatorname{Word}_{d}),\\&\quad (\forall (W : V \to \operatorname{Cell}_{d}),\;\operatorname{M}(\operatorname{M}(W))=W)\\&\quad \land \forall (W : V \to \operatorname{Cell}_{d}),\;\operatorname{M}(\psi_{N, c}^{-1}(\operatorname{M}(W)))=\operatorname{tick}_{N, \operatorname{R}^{-1}, c^{*}}(W)\\&\quad \quad \operatorname{where}\;\forall (i : V),\;c_{i}^{*}=\operatorname{R}(c_{i})+\mathbf{1}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/CellNetworks/Reversal.time_reversal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tommaso Toffoli and Norman H. Margolus (1990). *Invertible cellular automata: A review*. DOI: [10.1016/0167-2789(90)90185-R](https://doi.org/10.1016/0167-2789(90)90185-R). URL: <https://people.csail.mit.edu/nhm/ica.pdf>.

*Commentary.*

The word $\mathbf{1}$ has the digit $1$ on every axis. The theorem holds for every graph, all couplings and all controls. After the mirror map, one tick backwards is one tick forwards of the same network in which the digits turn by the inverse permutation $0 \mapsto 3 \mapsto 1 \mapsto 0$, $2 \mapsto 2$, with transformed controls.

Toffoli and Margolus call a bijection $\varphi$ of the states of an invertible system $T$ a time-reversal operator if $T^{-1}=\varphi^{-1}T\varphi$. The mirror map has this form, except that the system on the right side is another one: its digits turn the other way.

The identity behind the controls is $\operatorname{rot}^{-1}(a)+b=\operatorname{rot}^{-1}(a+\operatorname{rot}(b)+1)$ for digits $a$ and $b$. It holds because the turn is an affine map over $\mathbb{Z}/2$.

So the only trace of the direction of time is the direction in which the private digits turn. Can the public words alone show it?

**Definition 1.3 (Public histories).**

$$\begin{aligned}&\forall (d : \mathbb{N})(V : \operatorname{Type})(N : \operatorname{Net}_{d}(V))(c : V \to \operatorname{Word}_{d})(W : V \to \operatorname{Cell}_{d})(t : \mathbb{Z})(i : V),\\&\quad \operatorname{h}_{N, c, W}(t)_{i}=\operatorname{n}(\psi_{N, c}^{t}(W)_{i})\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/Reversal.history` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The control is constant in time, and $\operatorname{n}(p, n, u)=n$ is the present public word. The history records the present words of all cells at all times $t \in \mathbb{Z}$.

**Definition 1.4 (The turn under a control).**

$$\begin{aligned}&\forall (d : \mathbb{N})(\Delta, u : \operatorname{Word}_{d}),\;\operatorname{R}_{\Delta}(u)=\operatorname{R}(u+\Delta)\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/Reversal.turnBy` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is what happens to the private word in one tick.

**Theorem 1.5 (The fields drop out).**

$$\begin{aligned}&\forall (d : \mathbb{N})(V : \operatorname{Type})(N : \operatorname{Net}_{d}(V))(c, c' : V \to \operatorname{Word}_{d})(W : V \to \operatorname{Cell}_{d}),\\&\quad ((\exists (W' : V \to \operatorname{Cell}_{d}),\;\forall (t : \mathbb{Z}),\;\operatorname{h}_{N, c', W'}(t)=\operatorname{h}_{N, c, W}(-t)) \Leftrightarrow\\&\quad \forall (i : V),\;\exists (v : \operatorname{Word}_{d}),\;\forall (s : \mathbb{Z}),\\&\quad \quad \operatorname{F}(\operatorname{h}_{N, c, W}(s)_{i}, \operatorname{R}_{c_{i}'}^{-s}(v))=\operatorname{F}(\operatorname{h}_{N, c, W}(s)_{i}, \operatorname{R}_{c_{i}}^{s}(\operatorname{u}(W_{i}))))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/CellNetworks/Reversal.reversed_history_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The reversed history of $W$ is the history of some world under the controls $c'$ exactly if every cell has a private word $v$ that produces the same outputs while it turns against the original one. The fields do not occur in this condition, so it can be checked cell by cell once the history is known.

The reason is the symmetry of the rule in past and future: $\operatorname{h}(t+1)+\operatorname{h}(t-1)$ is the sum of the output and the field at the time $t$, and the field depends only on $\operatorname{h}(t)$.

**Definition 1.6 (The all-zero world).**

$$\begin{aligned}&\forall (d : \mathbb{N})(V : \operatorname{Type})(i : V),\;(W_{0})_{i}=(0, 0, 0)\end{aligned}$$

*Formalization.* `D5/S3/ObserverMemory/CellNetworks/Reversal.zeroWorld` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

All bits and all digits are zero.

**Theorem 1.7 (A history that cannot be reversed).**

$$\begin{aligned}&\forall (d : \mathbb{N})(V : \operatorname{Type})(N, N' : \operatorname{Net}_{d}(V)),\;V \neq \varnothing \Rightarrow\\&\quad \forall (g : \operatorname{Rel}_{d}(V))(c : V \to \operatorname{Word}_{d})(W : V \to \operatorname{Cell}_{d}),\\&\quad \quad \exists (t : \mathbb{Z}),\;\operatorname{h}_{N', c, W}(t) \neq g \operatorname{h}_{N, 0, W_{0}}(-t)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/CellNetworks/Reversal.no_reversed_history` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take the all-zero world of $N$ under the control zero and play its public history backwards. No world of $N$ shows this, under any control that is constant in time. It does not help to permute the cells and, at every cell, the axes arbitrarily, and it does not help to let another network $N'$ on the same cells try.

The proof looks at a cell $i$, at its image $i'=\pi(i)$ and at one axis. The public words of the all-zero world are the same on all axes. At the times $-1, 0, 1$ they are zero, at the times $-2$ and $2$ all bits are one, and at the times $3$ and $-3$ they are the parity of the number of neighbours and its complement. Let $a_{s}$ be the digit of a supposed world at $i'$ and at the time $s$. For every $s$ the output of $a_{-s}$ on the word at the time $s$, plus the field that $i'$ sees, has to equal the output and the field in the original world.

At the times $-1, 0, 1$ all fields vanish, and the outputs leave only $(a_{-1}, a_{0}, a_{1})=(3, 0, 1)$ and $(1, 2, 3)$. Let $x$ be the parity of the number of neighbours of $i$ in $N$ and $y$ that of $i'$ in $N'$. In the first case the time $2$ requires $x \neq y$, while the times $3$ and $-3$ together require $x=y$. In the second case it is the other way round. So there is no such digit.

The constant control matters. If the control may change from tick to tick and may be adapted to the history, there is no obstruction at all.

**Theorem 1.8 (Varying controls produce every sequence).**

$$\begin{aligned}&\forall (d : \mathbb{N})(V : \operatorname{Type})(N : \operatorname{Net}_{d}(V))(\nu : \mathbb{Z} \to V \to \operatorname{Bits}_{d}),\\&\quad \exists (c : \mathbb{Z} \to V \to \operatorname{Word}_{d})(X : \mathbb{Z} \to V \to \operatorname{Cell}_{d}),\\&\quad \quad (\forall (t : \mathbb{Z}),\;X(t+1)=\psi_{N, c(t)}(X(t))) \land \forall (t : \mathbb{Z})(i : V),\;\operatorname{n}(X(t)_{i})=\nu(t)_{i}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/CellNetworks/Reversal.exists_controls` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every sequence of public words, in particular every reversed history, is the public side of some trajectory. The digits $0$ and $1$ give the constant outputs $0$ and $1$, so a private word of these digits produces any required output, and the control can set the next private word freely.

The controls in the last theorem depend on the sequence. One schedule of controls that serves all worlds does not exist.

**Theorem 1.9 (No schedule of controls reverses all worlds).**

$$\begin{aligned}&\forall (d : \mathbb{N})(V : \operatorname{Type})(N, N' : \operatorname{Net}_{d}(V)),\;V \neq \varnothing \Rightarrow \forall (g : \operatorname{Rel}_{d}(V))(c, c' : \mathbb{Z} \to V \to \operatorname{Word}_{d}),\\&\quad \exists (X : \mathbb{Z} \to V \to \operatorname{Cell}_{d}),\;(\forall (t : \mathbb{Z}),\;X(t+1)=\psi_{N, c(t)}(X(t)))\\&\quad \land \forall (Y : \mathbb{Z} \to V \to \operatorname{Cell}_{d}),\;(\forall (t : \mathbb{Z}),\;Y(t+1)=\psi_{N', c'(t)}(Y(t))) \Rightarrow\\&\quad \quad \exists (t : \mathbb{Z}),\;\operatorname{n}(Y(t)) \neq g \operatorname{n}(X(-t))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/CellNetworks/Reversal.no_uniform_reversal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a schedule $c$ of controls for the forward direction, a schedule $c'$ that is meant to show the reversed histories, and any relabelling $g$ of the cells and axes. Then some trajectory of $N$ under $c$ has a reversed public history that no trajectory of $N$ under $c'$ shows, and no trajectory of any other network $N'$ on the same cells either.

The proof looks at one axis of one cell. At the time $0$ all present words consist of zeros and all previous words of ones, and the private digit is left open. The words at the times from $-2$ to $1$ then have to satisfy a small system of equations. For every choice of the two control digits that occur and of the parities of the two numbers of neighbours, some private digit violates it.

## References

- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/Reversal.exists_controls`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/Reversal.history`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/Reversal.mirror`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/Reversal.no_reversed_history`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/Reversal.no_uniform_reversal`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/Reversal.reversed_history_iff`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/Reversal.time_reversal`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/Reversal.turnBy`
- Truth anchor: `D5/S3/ObserverMemory/CellNetworks/Reversal.zeroWorld`
- Dependency: [D5/S3/ObserverMemory/CellNetworks/Symmetries](Symmetries.md)
- Narrative reference: [D5/S3/ObserverMemory/CellNetworks/Symmetries](Symmetries.md)
