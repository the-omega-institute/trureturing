# Towers over two letters

## Abstract

Over two letters every sequence of bodies belongs to one or two towers, the periodic towers number N^n + s^n for one integer s, and the towers form a full shift exactly when s vanishes.

This page specializes the towers of tiles to the alphabet $\mathbb{B}=\{0, 1\}$. Fix an index set $I$ with a marked index $i_{0}$ and a map $q : (I \to \mathbb{B}) \to \mathbb{B}$, called the readout. A tile is a square table $t(i, j)$ of zeros and ones with rows and columns indexed by $I$. A tower is a bi-infinite sequence $(w_{k})_{k \in \mathbb{Z}}$ of tiles in which the row $i_{0}$ of each tile lists the readouts of all rows of the tile below it: $w_{k+1}(i_{0}, j)=q(w_{k}(j, \cdot))$.

The rows of a tile $t$ other than the row $i_{0}$ form its body, written $\beta(t)$; the set of all bodies is $\operatorname{Body}(\mathbb{B}, i_{0})$. A body $b$ acts on one letter $a$ by $g_{b}(a)=q(u)$, where $u(i_{0})=a$ and $u(j)=q(b(j, \cdot))$ for $j \neq i_{0}$; this map $g$ is called $\operatorname{feed}_{i_{0}, q}$.

A map from $\mathbb{B}$ to itself is the identity, the negation or one of two constants. A constant erases the hidden letter; the other two keep it. This gives a complete picture for every readout.

Square brackets list standing assumptions. Writing $[\operatorname{DecidableEq}(I)]$ means that one can decide whether two elements of $I$ are equal; in ordinary mathematics this is always so.

**Theorem 1.1 (One or two towers over every body sequence).**

$$\begin{aligned}&\forall (I : \operatorname{Type})[\operatorname{DecidableEq}(I)][\operatorname{Finite}(I)](i_{0} : I)(q : (I \to \mathbb{B}) \to \mathbb{B})(g : \operatorname{Body}(\mathbb{B}, i_{0}) \to \mathbb{B} \to \mathbb{B}),\;g=\operatorname{feed}_{i_{0}, q} \Rightarrow\\&\quad (\forall (b : \mathbb{Z} \to \operatorname{Body}(\mathbb{B}, i_{0})),\;(\lvert \operatorname{Fib}_{i_{0}, q}(b) \rvert=1 \lor \lvert \operatorname{Fib}_{i_{0}, q}(b) \rvert=2)\\&\quad \quad \land (\lvert \operatorname{Fib}_{i_{0}, q}(b) \rvert=2 \Leftrightarrow \exists (m : \mathbb{Z}),\;\forall (k : \mathbb{Z}),\;k < m \Rightarrow \operatorname{Bijective}(g_{b_{k}})))\\&\quad \land (\operatorname{InjOn}(w \mapsto (\beta(w_{k}))_{k \in \mathbb{Z}}, \{w \mid \operatorname{Tower}_{i_{0}, q}(w)\}) \Leftrightarrow \operatorname{Ign}(q))\\&\quad \land ((\forall (b : \mathbb{Z} \to \operatorname{Body}(\mathbb{B}, i_{0})),\;\lvert \operatorname{Fib}_{i_{0}, q}(b) \rvert=2) \Leftrightarrow \operatorname{Add}(q))\\&\quad \land (\neg \operatorname{Ign}(q) \Rightarrow \neg \operatorname{Add}(q) \Rightarrow \operatorname{IsGdelta}(\{b : \mathbb{Z} \to \operatorname{Body}(\mathbb{B}, i_{0}) \mid \lvert \operatorname{Fib}_{i_{0}, q}(b) \rvert=1\})\\&\quad \quad \land \operatorname{Dense}(\{b : \mathbb{Z} \to \operatorname{Body}(\mathbb{B}, i_{0}) \mid \lvert \operatorname{Fib}_{i_{0}, q}(b) \rvert=1\}) \land \operatorname{Dense}(\{b : \mathbb{Z} \to \operatorname{Body}(\mathbb{B}, i_{0}) \mid \lvert \operatorname{Fib}_{i_{0}, q}(b) \rvert=2\}))\\&\operatorname{where}\\&\quad \operatorname{Ign}(q) \Leftrightarrow \forall (u, v : I \to \mathbb{B}),\;(\forall (j : I),\;j \neq i_{0} \Rightarrow u(j)=v(j)) \Rightarrow q(u)=q(v)\\&\quad \operatorname{Add}(q) \Leftrightarrow \exists (h : (I \setminus \{i_{0}\} \to \mathbb{B}) \to \mathbb{B}),\;\forall (u : I \to \mathbb{B}),\;q(u)=u(i_{0}) + h(u_{\mid I \setminus \{i_{0}\}}) \operatorname{mod} 2\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/NestedTowers/BinaryReadouts.fibre_sizes_bool` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here $\operatorname{Fib}_{i_{0}, q}(b)$ is the set of towers whose bodies are $b$. There are two of them exactly when no constant occurs among the maps $g_{b_{k}}$ below some layer. The condition $\operatorname{Ign}(q)$ says that the readout ignores the marked index, and $\operatorname{Add}(q)$ says that it adds the letter there modulo two. The expression with $\operatorname{InjOn}$ says that two different towers never have the same bodies. A G-delta set is a countable intersection of open sets, written $\operatorname{IsGdelta}$.

So there are three cases. If the readout ignores the marked index, the bodies determine the tower. If it adds the marked letter, every body sequence has two towers. In all other cases both numbers occur: one tower for a dense G-delta set of body sequences and two towers for a dense set.

If a letter $u(i_{0})$ matters for some words and is not simply added, then some body acts as a constant and another as a bijection. The general results on orbits then give the two dense sets. The letters other than $u(i_{0})$ can be any values of the readout, and a readout with only one value ignores the marked index.

**Definition 1.2 (The signed count of bodies).**

$$\begin{aligned}&\forall (I : \operatorname{Type})[\operatorname{DecidableEq}(I)](i_{0} : I)(q : (I \to \mathbb{B}) \to \mathbb{B})(g : \operatorname{Body}(\mathbb{B}, i_{0}) \to \mathbb{B} \to \mathbb{B}),\;g=\operatorname{feed}_{i_{0}, q} \Rightarrow\\&\quad \operatorname{s}(i_{0}, q)=\lvert \{b \in \operatorname{Body}(\mathbb{B}, i_{0}) \mid \forall (a : \mathbb{B}),\;g_{b}(a)=a\} \rvert-\lvert \{b \in \operatorname{Body}(\mathbb{B}, i_{0}) \mid \forall (a : \mathbb{B}),\;g_{b}(a)=1-a\} \rvert\end{aligned}$$

*Formalization.* `D5/S3/ConceptDynamics/Coding/NestedTowers/BinaryReadouts.signedCount` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Bodies that keep the hidden letter count positively, bodies that flip it count negatively, and bodies that erase it do not count.

**Theorem 1.3 (Periodic towers and full shifts).**

$$\begin{aligned}&\forall (I : \operatorname{Type})[\operatorname{DecidableEq}(I)][\operatorname{Finite}(I)](i_{0} : I)(q : (I \to \mathbb{B}) \to \mathbb{B})(N : \mathbb{N})(s : \mathbb{Z}),\;N=\lvert \operatorname{Body}(\mathbb{B}, i_{0}) \rvert \Rightarrow s=\operatorname{s}(i_{0}, q) \Rightarrow\\&\quad (\forall (n : \mathbb{N}),\;1 \leq n \Rightarrow \operatorname{Finite}(\{w \mid \operatorname{Tower}_{i_{0}, q}(w) \land \forall (k : \mathbb{Z}),\;w_{k+n}=w_{k}\}) \land \lvert \{w \mid \operatorname{Tower}_{i_{0}, q}(w) \land \forall (k : \mathbb{Z}),\;w_{k+n}=w_{k}\} \rvert=N^{n}+s^{n})\\&\quad \land (\forall (z : \mathbb{C}),\;\lvert z \rvert < N^{-1} \Rightarrow \exists (S : \mathbb{C}),\\&\quad \quad \sum_{n=1}^{\infty} \frac{1}{n}\lvert \{w \mid \operatorname{Tower}_{i_{0}, q}(w) \land \forall (k : \mathbb{Z}),\;w_{k+n}=w_{k}\} \rvert z^{n}=S \land \exp(S)=\frac{1}{(1-Nz)(1-sz)})\\&\quad \land ((\exists (R : \mathbb{N}),\;\operatorname{Conj}(\operatorname{TowerShift}_{i_{0}, q}, \{1, ..., R\}^{\mathbb{Z}})) \Leftrightarrow s=0)\\&\quad \land (s=0 \Rightarrow \operatorname{Conj}(\operatorname{TowerShift}_{i_{0}, q}, \{1, ..., N\}^{\mathbb{Z}}))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/NestedTowers/BinaryReadouts.periodic_towers_bool` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Rufus Bowen and Oscar E. Lanford III (1970). *Zeta functions of restrictions of the shift transformation*. URL: <https://people.math.harvard.edu/~knill/history/lanford/papers/BowenLanford.pdf>.

*Acknowledgement.* Douglas Lind and Brian Marcus (2021). *An Introduction to Symbolic Dynamics and Coding*. DOI: [10.1017/9781108899727](https://doi.org/10.1017/9781108899727). URL: <https://sites.math.washington.edu/SymbolicDynamics/toc.html>.

*Commentary.*

The set $\operatorname{TowerShift}_{i_{0}, q}$ of all towers is a subshift, and $\operatorname{Conj}$ means conjugate: some homeomorphism commutes with the shift. Two integers, the number $N$ of bodies and the signed count $s$, determine all periodic counts and the zeta function, and the towers form a full shift exactly when $s=0$.

The transfer matrix has two rows with sum $N$. Its eigenvalues are $N$ and $s$, which gives the counts and the zeta function. If $s=0$ the two rows are equal, and then the space of towers is conjugate to the full shift on $N$ symbols. If the towers were conjugate to the full shift on $R$ symbols, then $R=N+s$ and $R^{2}=N^{2}+s^{2}$, hence $2Ns=0$ and $s=0$.

**Definition 1.4 (The parity readout).**

$$\begin{aligned}&\forall (I : \operatorname{Type})[\operatorname{Finite}(I)](u : I \to \mathbb{B}),\;\operatorname{parity}(u)=\sum_{j \in I} u(j) \operatorname{mod} 2\end{aligned}$$

*Formalization.* `D5/S3/ConceptDynamics/Coding/NestedTowers/BinaryReadouts.parity` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The value is one exactly when the word has an odd number of ones.

**Theorem 1.5 (Parity: two towers everywhere, yet a full shift).**

$$\begin{aligned}&\forall (I : \operatorname{Type})[\operatorname{DecidableEq}(I)][\operatorname{Finite}(I)](i_{0} : I)(q : (I \to \mathbb{B}) \to \mathbb{B})(N : \mathbb{N}),\;q=\operatorname{parity} \Rightarrow N=\lvert \operatorname{Body}(\mathbb{B}, i_{0}) \rvert \Rightarrow\\&\quad (\forall (b : \mathbb{Z} \to \operatorname{Body}(\mathbb{B}, i_{0})),\;\lvert \operatorname{Fib}_{i_{0}, q}(b) \rvert=2)\\&\quad \land (\operatorname{s}(i_{0}, q)=0 \Leftrightarrow 2 \leq \lvert I \rvert)\\&\quad \land (2 \leq \lvert I \rvert \Rightarrow \operatorname{Conj}(\operatorname{TowerShift}_{i_{0}, q}, \{1, ..., N\}^{\mathbb{Z}}))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/NestedTowers/BinaryReadouts.parity_two_to_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With parity as readout every body sequence leaves exactly one bit undetermined for the whole tower. If there are at least two indices, the space of towers is nevertheless a full shift on as many symbols as there are bodies. The conjugacy is therefore not the map that takes bodies, and counting periodic towers does not show whether the bodies determine the tower.

The parity of a body decides whether it keeps or flips the hidden letter. Changing one cell of a body turns one case into the other, so both occur equally often. For an index set with one element there is only the empty body, it keeps the letter, and $s=1$. By the theorem on periodic towers the space of towers is then not conjugate to any full shift.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/BinaryReadouts.fibre_sizes_bool`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/BinaryReadouts.parity`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/BinaryReadouts.parity_two_to_one`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/BinaryReadouts.periodic_towers_bool`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/BinaryReadouts.signedCount`
- Dependency: [D5/S0/Observation/MatrixTracePowerSum](../../../../S0/Observation/MatrixTracePowerSum.md)
- Dependency: [D5/S1/Dynamics/Symbolic/SkewProductGenericity](../../../../S1/Dynamics/Symbolic/SkewProductGenericity.md)
- Dependency: [D5/S3/ConceptDynamics/Coding/NestedTowers/EdgeShift](EdgeShift.md)
