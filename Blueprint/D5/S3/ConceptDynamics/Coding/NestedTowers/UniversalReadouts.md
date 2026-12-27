# Towers that record full rows

## Abstract

For the readout that asks whether a row is completely filled, the towers are described exactly: which bodies carry two towers, how many periodic towers and stacks of layers there are, and which invariant measures exist.

Let $\mathbb{B}=\{0, 1\}$. Fix a finite index set $I$ with a marked index $i_{0}$ and a map $q : (I \to \mathbb{B}) \to \mathbb{B}$, called the readout. A tile is a square table $t(i, j)$ of zeros and ones with rows and columns indexed by $I$. A tower is a bi-infinite sequence $(w_{k})_{k \in \mathbb{Z}}$ of tiles in which the row $i_{0}$ of each tile lists the readouts of all rows of the tile below it: $w_{k+1}(i_{0}, j)=q(w_{k}(j, \cdot))$.

Here the readout asks whether every letter of a row equals a fixed bit $c$. For $c=1$ it is the logical AND: the answer is one exactly when the row is full. For $c=0$ it is the logical OR: the answer is zero exactly when the row is empty. A tile all of whose cells equal $c$ is called full. The rows of a tile other than the row $i_{0}$ form its body $\beta(t)$, and $\operatorname{Body}(\mathbb{B}, i_{0})$ is the set of all bodies.

Consider the constant tower of full tiles. Every readout is $c$ and the tower law holds. Now change the corner $(i_{0}, i_{0})$ of every tile to $1-c$. The window then contains the letter $1-c$, so its readout is $1-c$, and this is the corner of the next layer. So the tower law holds again. Both towers have the same bodies, and the difference is carried from infinitely far below. The theorems on this page say that this is the only ambiguity.

**Definition 1.1 (The readout that detects one letter).**

$$\begin{aligned}&\forall (I : \operatorname{Type})[\operatorname{Finite}(I)](c : \mathbb{B})(u : I \to \mathbb{B}),\\&\quad ((\forall (j : I),\;u(j)=c) \Rightarrow \operatorname{allEq}_{c}(u)=c) \land (\neg (\forall (j : I),\;u(j)=c) \Rightarrow \operatorname{allEq}_{c}(u)=1-c)\end{aligned}$$

*Formalization.* `D5/S3/ConceptDynamics/Coding/NestedTowers/UniversalReadouts.allEq` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Thus $\operatorname{allEq}_{1}$ is the universal readout AND, and $\operatorname{allEq}_{0}$ is the existential readout OR.

**Definition 1.2 (Full tiles).**

$$\begin{aligned}&\forall (I : \operatorname{Type})(c : \mathbb{B})(t : I \to I \to \mathbb{B}),\;\operatorname{Full}_{c}(t) \Leftrightarrow \forall (i, j : I),\;t(i, j)=c\end{aligned}$$

*Formalization.* `D5/S3/ConceptDynamics/Coding/NestedTowers/UniversalReadouts.TileFull` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For $c=0$ these are the empty tiles.

**Definition 1.3 (Full bodies).**

$$\begin{aligned}&\forall (I : \operatorname{Type})(c : \mathbb{B})(i_{0} : I)(b : \operatorname{Body}(\mathbb{B}, i_{0})),\;\operatorname{Full}_{c}(b) \Leftrightarrow \forall (i, j : I),\;i \neq i_{0} \Rightarrow b(i, j)=c\end{aligned}$$

*Formalization.* `D5/S3/ConceptDynamics/Coding/NestedTowers/UniversalReadouts.BodyFull` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A body has no row $i_{0}$. If $i_{0}$ is the only index, the body has no cells and counts as full.

**Theorem 1.4 (Which bodies carry two towers).**

$$\begin{aligned}&\forall (I : \operatorname{Type})[\operatorname{Finite}(I)](i_{0} : I)(c : \mathbb{B})(q : (I \to \mathbb{B}) \to \mathbb{B}),\;q=\operatorname{allEq}_{c} \Rightarrow\\&\quad (\forall (b : \mathbb{Z} \to \operatorname{Body}(\mathbb{B}, i_{0})),\;(\lvert \operatorname{Fib}_{i_{0}, q}(b) \rvert=2 \Leftrightarrow \exists (l : \mathbb{Z}),\;\forall (k : \mathbb{Z}),\;k \leq l \Rightarrow \operatorname{Full}_{c}(b_{k}))\\&\quad \quad \land (\lvert \operatorname{Fib}_{i_{0}, q}(b) \rvert=1 \Leftrightarrow \neg \exists (l : \mathbb{Z}),\;\forall (k : \mathbb{Z}),\;k \leq l \Rightarrow \operatorname{Full}_{c}(b_{k})))\\&\quad \land (\forall (b : \mathbb{Z} \to \operatorname{Body}(\mathbb{B}, i_{0})),\;\forall w \in \operatorname{Fib}_{i_{0}, q}(b),\;\forall w' \in \operatorname{Fib}_{i_{0}, q}(b),\;w \neq w' \Rightarrow \forall (s : \mathbb{Z} \cup \{\infty\}),\\&\quad \quad s=\operatorname{sup}\{l \in \mathbb{Z} \mid \forall (k : \mathbb{Z}),\;k \leq l \Rightarrow \operatorname{Full}_{c}(b_{k})\} \Rightarrow\\&\quad \quad \forall (k : \mathbb{Z})(i, j : I),\;w_{k}(i, j) \neq w'_{k}(i, j) \Leftrightarrow (i=i_{0} \land j=i_{0} \land k \leq s+2))\\&\quad \land (\forall (w : \mathbb{Z} \to I \to I \to \mathbb{B}),\;\operatorname{Tower}_{i_{0}, q}(w) \Rightarrow \forall (k : \mathbb{Z}),\;w_{k}(i_{0}, i_{0})=c \Leftrightarrow \operatorname{Full}_{c}(w_{k-2}))\\&\quad \land (\forall (w, w' : \mathbb{Z} \to I \to I \to \mathbb{B}),\;\operatorname{Tower}_{i_{0}, q}(w) \Rightarrow \operatorname{Tower}_{i_{0}, q}(w') \Rightarrow \forall (k : \mathbb{Z}),\\&\quad \quad \beta(w_{k})=\beta(w'_{k}) \Rightarrow \beta(w_{k-1})=\beta(w'_{k-1}) \Rightarrow (\operatorname{Full}_{c}(w_{k-2}) \Leftrightarrow \operatorname{Full}_{c}(w'_{k-2})) \Rightarrow w_{k}=w'_{k})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/NestedTowers/UniversalReadouts.fibre_allEq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The set $\operatorname{Fib}_{i_{0}, q}(b)$ consists of the towers with the bodies $b$. It has two elements if all bodies below some layer are full, and one element otherwise. If $s$ is the last layer such that all bodies up to it are full, then the two towers differ in the corner of every layer up to $s+2$ and nowhere else. If all bodies are full, then $s=\infty$ and they differ in every corner.

The last two parts describe what a layer remembers. Its corner says whether the tile two layers below is full. This one bit and the bodies of the layer itself and of the layer below determine all cells.

By the tower law the corner of the layer $k$ equals $c$ exactly when the window of the layer $k-1$ is constantly $c$, and an entry of that window is $c$ exactly when a row of the layer $k-2$ is full. A body that is not full therefore forces the corner two layers above it to be $1-c$ and removes the ambiguity. Up to the layer $s+2$ one may choose all corners equal to $c$ or all equal to $1-c$.

**Theorem 1.5 (Periodic towers, stacks of layers and entropy).**

$$\begin{aligned}&\forall (I : \operatorname{Type})[\operatorname{Finite}(I)](i_{0} : I)(c : \mathbb{B})(q : (I \to \mathbb{B}) \to \mathbb{B})(m, N : \mathbb{N}),\;q=\operatorname{allEq}_{c} \Rightarrow m=\lvert I \rvert \Rightarrow N=2^{m(m-1)} \Rightarrow\\&\quad (\forall (n : \mathbb{N}),\;1 \leq n \Rightarrow \lvert \{w \mid \operatorname{Tower}_{i_{0}, q}(w) \land \forall (k : \mathbb{Z}),\;w_{k+n}=w_{k}\} \rvert=N^{n}+1)\\&\quad \land (\forall (z : \mathbb{C}),\;\lvert z \rvert < N^{-1} \Rightarrow \exists (S : \mathbb{C}),\\&\quad \quad \sum_{n=1}^{\infty} \frac{1}{n}\lvert \{w \mid \operatorname{Tower}_{i_{0}, q}(w) \land \forall (k : \mathbb{Z}),\;w_{k+n}=w_{k}\} \rvert z^{n}=S \land \exp(S)=\frac{1}{(1-Nz)(1-z)})\\&\quad \land (\forall (L : \mathbb{N}),\;1 \leq L \Rightarrow \lvert \operatorname{Stacks}_{i_{0}, q}(L) \rvert=2^{m}N^{L})\\&\quad \land \lim_{L \to \infty} \frac{\log \lvert \operatorname{Stacks}_{i_{0}, q}(L) \rvert}{L}=m(m-1)\log 2\\&\quad \land \forall (R : \mathbb{N}),\;\neg \operatorname{Conj}(\operatorname{TowerShift}_{i_{0}, q}, \{1, ..., R\}^{\mathbb{Z}})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/NestedTowers/UniversalReadouts.periodic_towers_allEq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Rufus Bowen and Oscar E. Lanford III (1970). *Zeta functions of restrictions of the shift transformation*. URL: <https://people.math.harvard.edu/~knill/history/lanford/papers/BowenLanford.pdf>.

*Acknowledgement.* Douglas Lind and Brian Marcus (2021). *An Introduction to Symbolic Dynamics and Coding*. DOI: [10.1017/9781108899727](https://doi.org/10.1017/9781108899727). URL: <https://sites.math.washington.edu/SymbolicDynamics/toc.html>.

*Commentary.*

There are $N$ bodies. A periodic sequence of bodies carries one tower, except for the sequence of full bodies, which carries two. This explains the term $+1$. The set $\operatorname{Stacks}_{i_{0}, q}(L)$ contains the stacks of $L$ consecutive layers that occur in towers; the factor $2^{m}$ is the number of possible lowest windows.

The exponential of the series is the zeta function, which collects the numbers of periodic towers. The set $\operatorname{TowerShift}_{i_{0}, q}$ of all towers has the same entropy per layer as the full shift on $N$ symbols. It is nevertheless not conjugate to any full shift, that is, no homeomorphism that commutes with the shift identifies them, because a full shift on $R$ symbols has $R^{n}$ points of period $n$, and $R=N+1$ contradicts $R^{2}=N^{2}+1$.

Exactly one body keeps the hidden letter, namely the full body, and no body flips it, so the signed count of bodies is one. The general formulas for readouts with two letters then give the first two parts, and the general count of stacks gives the next two.

**Definition 1.6 (Towers without a full tile).**

$$\begin{aligned}&\forall (I : \operatorname{Type})[\operatorname{Finite}(I)](i_{0} : I)(c : \mathbb{B})(q : (I \to \mathbb{B}) \to \mathbb{B}),\;q=\operatorname{allEq}_{c} \Rightarrow\\&\quad \operatorname{Unfilled}_{i_{0}, c}=\{w : \mathbb{Z} \to I \to I \to \mathbb{B} \mid \operatorname{Tower}_{i_{0}, q}(w) \land \forall (k : \mathbb{Z}),\;\neg \operatorname{Full}_{c}(w_{k})\}\end{aligned}$$

*Formalization.* `D5/S3/ConceptDynamics/Coding/NestedTowers/UniversalReadouts.unfilledShift` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This set is closed and invariant under the shift, so it is a two-sided subshift.

**Theorem 1.7 (The two invariant parts).**

$$\begin{aligned}&\forall (I : \operatorname{Type})[\operatorname{Finite}(I)](i_{0} : I)(c : \mathbb{B})(q : (I \to \mathbb{B}) \to \mathbb{B}),\;q=\operatorname{allEq}_{c} \Rightarrow\\&\quad \operatorname{Unfilled}_{i_{0}, c}=\{w \mid \operatorname{Tower}_{i_{0}, q}(w) \land \forall (k : \mathbb{Z}),\;w_{k}(i_{0}, i_{0})=1-c\}\\&\quad \land (\exists e \in \operatorname{Homeo}(\operatorname{Unfilled}_{i_{0}, c}, \operatorname{Body}(\mathbb{B}, i_{0})^{\mathbb{Z}}),\;(\forall w \in \operatorname{Unfilled}_{i_{0}, c},\;\forall (k : \mathbb{Z}),\;e(w)_{k}=\beta(w_{k}))\\&\quad \quad \land \forall w \in \operatorname{Unfilled}_{i_{0}, c},\;e(\sigma w)=\sigma(e(w)))\\&\quad \land (\forall (w : \mathbb{Z} \to I \to I \to \mathbb{B})(n : \mathbb{Z}),\;\operatorname{Tower}_{i_{0}, q}(w) \land (\exists (k : \mathbb{Z}),\;\operatorname{Full}_{c}(w_{k})) \Rightarrow \operatorname{Tower}_{i_{0}, q}(\sigma^{n}w) \land \exists (k : \mathbb{Z}),\;\operatorname{Full}_{c}((\sigma^{n}w)_{k}))\\&\quad \land (\forall (w : \mathbb{Z} \to I \to I \to \mathbb{B}),\;\operatorname{Tower}_{i_{0}, q}(w) \Rightarrow \forall (k : \mathbb{Z}),\;\operatorname{Full}_{c}(w_{k}) \Rightarrow \forall (j : \mathbb{Z}),\;j \leq k \Rightarrow \operatorname{Full}_{c}(w_{j}))\\&\quad \land \operatorname{BijOn}(w \mapsto (\beta(w_{k}))_{k \in \mathbb{Z}}, \{w \mid \operatorname{Tower}_{i_{0}, q}(w) \land \exists (k : \mathbb{Z}),\;\operatorname{Full}_{c}(w_{k})\}, \{b : \mathbb{Z} \to \operatorname{Body}(\mathbb{B}, i_{0}) \mid \exists (l : \mathbb{Z}),\;\forall (k : \mathbb{Z}),\;k \leq l \Rightarrow \operatorname{Full}_{c}(b_{k})\})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/NestedTowers/UniversalReadouts.split_allEq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here $\sigma$ is the shift of the layers, $\operatorname{Homeo}(S, T)$ is the set of homeomorphisms from $S$ onto $T$, and $\operatorname{BijOn}(h, S, T)$ says that $h$ maps $S$ bijectively onto $T$. The towers without a full tile are exactly those whose corners all differ from $c$, and for them the bodies are free coordinates: taking bodies is a conjugacy onto the full shift over the set of bodies. The other towers contain a full tile. Then every layer below it is full as well, and such towers correspond one to one to the body sequences that are full below some layer.

If the tile at the layer $k$ is full, its window says that all rows of the layer $k-1$ are full. This argument repeats downwards.

**Theorem 1.8 (Invariant measures do not see the transition).**

$$\begin{aligned}&\forall (I : \operatorname{Type})[\operatorname{Finite}(I)](i_{0} : I)(c : \mathbb{B})(q : (I \to \mathbb{B}) \to \mathbb{B})(\mu : \operatorname{Measure}(\mathbb{Z} \to I \to I \to \mathbb{B}))[\operatorname{FiniteMeasure}(\mu)],\;q=\operatorname{allEq}_{c} \Rightarrow (\forall (E : \operatorname{Set}(\mathbb{Z} \to I \to I \to \mathbb{B})),\;\operatorname{Measurable}(E) \Rightarrow \mu(\{w \mid \sigma w \in E\})=\mu(E)) \Rightarrow\\&\quad \mu(\{w \mid \operatorname{Tower}_{i_{0}, q}(w) \land (\exists (k : \mathbb{Z}),\;\operatorname{Full}_{c}(w_{k})) \land \neg \forall (k : \mathbb{Z}),\;\operatorname{Full}_{c}(w_{k})\})=0\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/NestedTowers/UniversalReadouts.measure_filled_not_full` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every finite measure that is invariant under the shift ignores the towers that are full below some layer but not everywhere. Up to a null set, a tower with a full tile is therefore the constant full tower.

Such a tower has a last full layer. The sets of towers whose last full layer is $k$, for the different integers $k$, are disjoint and are shifted into each other, so they have equal measure. A finite measure cannot give infinitely many disjoint sets the same positive mass.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/UniversalReadouts.BodyFull`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/UniversalReadouts.TileFull`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/UniversalReadouts.allEq`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/UniversalReadouts.fibre_allEq`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/UniversalReadouts.measure_filled_not_full`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/UniversalReadouts.periodic_towers_allEq`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/UniversalReadouts.split_allEq`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/UniversalReadouts.unfilledShift`
- Dependency: [D5/S3/ConceptDynamics/Coding/NestedTowers/BinaryReadouts](BinaryReadouts.md)
- Dependency: [D5/S3/ConceptDynamics/Coding/NestedTowers/LayerStacks](LayerStacks.md)
