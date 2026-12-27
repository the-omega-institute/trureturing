# Coordinates for towers of tiles

## Abstract

A tower of tiles is the same as a free sequence of bodies together with one hidden letter per layer that the bodies drive; the bodies determine the tower exactly when all long composites of these actions are constant.

Fix an alphabet $A$, an index set $I$ with a marked index $i_{0}$, and a map $q : (I \to A) \to A$, called the readout. A tile is a square table $t(i, j)$ of letters with rows and columns indexed by $I$. A tower is a bi-infinite sequence $(w_{k})_{k \in \mathbb{Z}}$ of tiles in which the row $i_{0}$ of each tile lists the readouts of all rows of the tile below it: $w_{k+1}(i_{0}, j)=q(w_{k}(j, \cdot))$.

The tower is self-similar in the following sense: every tile is summarized by one row of the next tile. For a four by four by four block of voxels cut into eight octants, the readout can say whether an octant is completely filled, and the next block then shows the eight answers in one of its own octants.

All rows except the row $i_{0}$ can be chosen freely. The row $i_{0}$ is then forced, except that its own entry at $i_{0}$ depends on the row $i_{0}$ of the layer below, and so on without end. This page makes the remaining freedom explicit.

Square brackets list standing assumptions, for example that a set is finite or carries the discrete topology. Writing $[\operatorname{DecidableEq}(I)]$ means that equality of indices can be decided; in ordinary mathematics this is always so.

**Definition 1.1 (Towers).**

$$\begin{aligned}&\forall (A, I : \operatorname{Type})(i_{0} : I)(q : (I \to A) \to A)(w : \mathbb{Z} \to I \to I \to A),\\&\quad \operatorname{Tower}_{i_{0}, q}(w) \Leftrightarrow \forall (k : \mathbb{Z})(j : I),\;w_{k+1}(i_{0}, j)=q(w_{k}(j, \cdot))\end{aligned}$$

*Formalization.* `D5/S3/ConceptDynamics/Coding/NestedTowers/TowerCoordinates.IsTower` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The row $i_{0}$ of the layer $k+1$ is called the window. It contains one readout for each row of the layer $k$.

**Definition 1.2 (Bodies).**

$$\begin{aligned}&\forall (A, I : \operatorname{Type})(i_{0} : I),\;\operatorname{Body}(A, i_{0})=\{i \in I \mid i \neq i_{0}\} \to I \to A\end{aligned}$$

*Formalization.* `D5/S3/ConceptDynamics/Coding/NestedTowers/TowerCoordinates.Body` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A body is a table that has all rows except the row $i_{0}$.

**Definition 1.3 (The body of a tile).**

$$\begin{aligned}&\forall (A, I : \operatorname{Type})(i_{0} : I)(t : I \to I \to A)(i, j : I),\;i \neq i_{0} \Rightarrow \beta(t)(i, j)=t(i, j)\end{aligned}$$

*Formalization.* `D5/S3/ConceptDynamics/Coding/NestedTowers/TowerCoordinates.body` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The map $\beta$ forgets the window.

**Definition 1.4 (Towers over a given sequence of bodies).**

$$\begin{aligned}&\forall (A, I : \operatorname{Type})(i_{0} : I)(q : (I \to A) \to A)(b : \mathbb{Z} \to \operatorname{Body}(A, i_{0})),\\&\quad \operatorname{Fib}_{i_{0}, q}(b)=\{w : \mathbb{Z} \to I \to I \to A \mid \operatorname{Tower}_{i_{0}, q}(w) \land \forall (k : \mathbb{Z}),\;\beta(w_{k})=b_{k}\}\end{aligned}$$

*Formalization.* `D5/S3/ConceptDynamics/Coding/NestedTowers/TowerCoordinates.bodyFibre` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

These are the towers that look alike outside the windows.

**Theorem 1.5 (The number of bodies).**

$$\begin{aligned}&\forall (A, I : \operatorname{Type})[\operatorname{Finite}(I)](i_{0} : I),\;\lvert \operatorname{Body}(A, i_{0}) \rvert=\lvert A \rvert^{\lvert I \rvert (\lvert I \rvert-1)}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/NestedTowers/TowerCoordinates.card_body` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With $m$ indices a body has $m-1$ rows of $m$ letters. For an infinite alphabet both sides follow the convention that an infinite set has size zero.

**Definition 1.6 (The action of a body on one letter).**

$$\begin{aligned}&\forall (A, I : \operatorname{Type})[\operatorname{DecidableEq}(I)](i_{0} : I)(q : (I \to A) \to A)(b : \operatorname{Body}(A, i_{0}))(a : A)(u : I \to A),\\&\quad u(i_{0})=a \land (\forall (j : I),\;j \neq i_{0} \Rightarrow u(j)=q(b(j, \cdot))) \Rightarrow \operatorname{feed}_{i_{0}, q}(b, a)=q(u)\end{aligned}$$

*Formalization.* `D5/S3/ConceptDynamics/Coding/NestedTowers/TowerCoordinates.feed` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The word $u$ is the window that a tile with body $b$ hands to the next layer if its own window has the readout $a$. The value is the readout of that next window. Below, $g_{b}$ abbreviates the map $a \mapsto \operatorname{feed}_{i_{0}, q}(b, a)$.

**Definition 1.7 (The tower with given bodies and hidden letters).**

$$\begin{aligned}&\forall (A, I : \operatorname{Type})[\operatorname{DecidableEq}(I)](i_{0} : I)(q : (I \to A) \to A)(b : \mathbb{Z} \to \operatorname{Body}(A, i_{0}))(y : \mathbb{Z} \to A)(k : \mathbb{Z}),\\&\quad (\forall (i, j : I),\;i \neq i_{0} \Rightarrow \operatorname{asm}(b, y)_{k}(i, j)=b_{k}(i, j))\\&\quad \land (\forall (j : I),\;j \neq i_{0} \Rightarrow \operatorname{asm}(b, y)_{k}(i_{0}, j)=q(b_{k-1}(j, \cdot)))\\&\quad \land \operatorname{asm}(b, y)_{k}(i_{0}, i_{0})=y_{k-1}\end{aligned}$$

*Formalization.* `D5/S3/ConceptDynamics/Coding/NestedTowers/TowerCoordinates.assemble` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The body of the layer $k$ is $b_{k}$. Its window is read off the body one layer below, except for the corner $(i_{0}, i_{0})$, which is a hidden letter.

**Theorem 1.8 (Towers are bodies with an orbit).**

$$\begin{aligned}&\forall (A, I : \operatorname{Type})[\operatorname{DecidableEq}(I)](i_{0} : I)(q : (I \to A) \to A)(g : \operatorname{Body}(A, i_{0}) \to A \to A)(C : (\mathbb{Z} \to I \to I \to A) \to (\mathbb{Z} \to \operatorname{Body}(A, i_{0})) \times (\mathbb{Z} \to A)),\\&\quad g=\operatorname{feed}_{i_{0}, q} \Rightarrow (\forall (w : \mathbb{Z} \to I \to I \to A),\;C(w)=((\beta(w_{k}))_{k \in \mathbb{Z}}, (q(w_{k}(i_{0}, \cdot)))_{k \in \mathbb{Z}})) \Rightarrow\\&\quad \operatorname{BijOn}(C, \{w \mid \operatorname{Tower}_{i_{0}, q}(w)\}, \{(b, y) \mid y \in \operatorname{Orb}_{g}(b)\})\\&\quad \land \operatorname{InvOn}(\operatorname{asm}, C, \{w \mid \operatorname{Tower}_{i_{0}, q}(w)\}, \{(b, y) \mid y \in \operatorname{Orb}_{g}(b)\})\\&\quad \land \forall (b : \mathbb{Z} \to \operatorname{Body}(A, i_{0})),\;\operatorname{Fib}_{i_{0}, q}(b)=\{\operatorname{asm}(b, y) \mid y \in \operatorname{Orb}_{g}(b)\}\\&\quad \quad \land \lvert \operatorname{Fib}_{i_{0}, q}(b) \rvert=\lvert \operatorname{Orb}_{g}(b) \rvert\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/NestedTowers/TowerCoordinates.invOn_assemble` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An orbit $y \in \operatorname{Orb}_{g}(b)$ is a sequence of letters with $y_{k+1}=g_{b_{k}}(y_{k})$ for all $k$. The map $C$ sends a tower to its bodies and to the readouts $y_{k}$ of its windows. It is a bijection onto the pairs of a body sequence and an orbit over it, and $\operatorname{InvOn}$ says that $\operatorname{asm}$ is its two-sided inverse there. The bodies are arbitrary. The towers over a body sequence $b$ correspond one to one to the orbits over $b$.

The general count of orbits therefore applies. Over a finite nonempty alphabet every body sequence belongs to at least one and at most $\lvert A \rvert$ towers, and their exact number is the largest number of hidden letters that all finite pasts allow at one time.

By the tower law the cell $(i_{0}, j)$ of the layer $k$ is $q(w_{k-1}(j, \cdot))$. For $j \neq i_{0}$ this is a readout of the body one layer below, and for $j=i_{0}$ it is $y_{k-1}$. Applying $q$ to the window gives the rule for $y$.

**Theorem 1.9 (When the bodies determine the tower).**

$$\begin{aligned}&\forall (A, I : \operatorname{Type})[\operatorname{Finite}(A)][\operatorname{DecidableEq}(I)](i_{0} : I)(q : (I \to A) \to A)(g : \operatorname{Body}(A, i_{0}) \to A \to A)(n : \mathbb{N}),\;g=\operatorname{feed}_{i_{0}, q} \Rightarrow \lvert A \rvert-1 \leq n \Rightarrow\\&\quad (\operatorname{InjOn}(w \mapsto (\beta(w_{k}))_{k \in \mathbb{Z}}, \{w \mid \operatorname{Tower}_{i_{0}, q}(w)\}) \Leftrightarrow\\&\quad \quad \forall (u : \operatorname{List}(\operatorname{Body}(A, i_{0}))),\;\lvert u \rvert=n \Rightarrow \forall (a, c : A),\;g_{u}(a)=g_{u}(c))\\&\quad \land (\operatorname{InjOn}(w \mapsto (\beta(w_{k}))_{k \in \mathbb{Z}}, \{w \mid \operatorname{Tower}_{i_{0}, q}(w)\}) \Leftrightarrow\\&\quad \quad \forall (w, w' : \mathbb{Z} \to I \to I \to A),\;\operatorname{Tower}_{i_{0}, q}(w) \Rightarrow \operatorname{Tower}_{i_{0}, q}(w') \Rightarrow \forall (k : \mathbb{Z}),\\&\quad \quad \quad (\forall (j : \mathbb{Z}),\;k-\lvert A \rvert \leq j \land j \leq k \Rightarrow \beta(w_{j})=\beta(w'_{j})) \Rightarrow w_{k}=w'_{k})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/NestedTowers/TowerCoordinates.injOn_body_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* M. Perles and M. O. Rabin and E. Shamir (1963). *The Theory of Definite Automata*. DOI: [10.1109/PGEC.1963.263534](https://doi.org/10.1109/PGEC.1963.263534).

*Commentary.*

For a list $u=[u_{1}, ..., u_{n}]$ of bodies, $g_{u}$ is the composite that applies $g_{u_{1}}$ first. Two different towers never have the same bodies exactly when all composites of $n$ maps $g_{b}$ are constant, for any one length $n \geq \lvert A \rvert-1$. Then each layer is a function of the bodies of the layers $k-\lvert A \rvert, ..., k$.

Injectivity of the body map means that no body sequence carries two orbits of the hidden letter. The general criterion for orbits gives the first equivalence. The window of the layer $k$ needs the body $b_{k-1}$ and the letter $y_{k-1}$, and that letter depends on $\lvert A \rvert-1$ further bodies.

**Theorem 1.10 (The length of the test cannot be shortened).**

$$\begin{aligned}&\forall (A, I : \operatorname{Type})[\operatorname{DecidableEq}(I)](i_{0} : I),\;2 \leq \lvert A \rvert \Rightarrow \exists (q : (I \to A) \to A)(g : \operatorname{Body}(A, i_{0}) \to A \to A),\;g=\operatorname{feed}_{i_{0}, q}\\&\quad \land \operatorname{InjOn}(w \mapsto (\beta(w_{k}))_{k \in \mathbb{Z}}, \{w \mid \operatorname{Tower}_{i_{0}, q}(w)\})\\&\quad \land \exists (u : \operatorname{List}(\operatorname{Body}(A, i_{0}))),\;\lvert u \rvert=\lvert A \rvert-2 \land \exists (a, c : A),\;g_{u}(a) \neq g_{u}(c)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/NestedTowers/TowerCoordinates.exists_injOn_body_and_nonconstant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* M. Perles and M. O. Rabin and E. Shamir (1963). *The Theory of Definite Automata*. DOI: [10.1109/PGEC.1963.263534](https://doi.org/10.1109/PGEC.1963.263534).

*Commentary.*

Number the letters by $0, 1, ..., \lvert A \rvert-1$ and let $q(u)=\max(u(i_{0})-1, 0)$. Each body lowers the hidden letter by one until it reaches zero. After $\lvert A \rvert-2$ steps the largest letter has become $1$ and not yet $0$, and one more step makes every composite constant.

**Definition 1.11 (The subshift of letter sequences with an orbit).**

$$\begin{aligned}&\forall (A, B : \operatorname{Type})[\operatorname{Topology}(A)][\operatorname{Discrete}(A)][\operatorname{Topology}(B)][\operatorname{Discrete}(B)](g : B \to A \to A),\\&\quad \operatorname{OrbitShift}(g)=\{(b, y) : \mathbb{Z} \to B \times A \mid y \in \operatorname{Orb}_{g}(b)\}\end{aligned}$$

*Formalization.* `D5/S3/ConceptDynamics/Coding/NestedTowers/TowerCoordinates.orbitShift` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Douglas Lind and Brian Marcus (2021). *An Introduction to Symbolic Dynamics and Coding*. DOI: [10.1017/9781108899727](https://doi.org/10.1017/9781108899727). URL: <https://sites.math.washington.edu/SymbolicDynamics/toc.html>.

*Commentary.*

A sequence of pairs is identified with a pair of sequences. The set is closed and the shift maps it into itself.

**Definition 1.12 (The space of towers).**

$$\begin{aligned}&\forall (A, I : \operatorname{Type})[\operatorname{Topology}(A)][\operatorname{Discrete}(A)][\operatorname{Finite}(I)](i_{0} : I)(q : (I \to A) \to A),\;\operatorname{TowerShift}_{i_{0}, q}=\{w : \mathbb{Z} \to I \to I \to A \mid \operatorname{Tower}_{i_{0}, q}(w)\}\end{aligned}$$

*Formalization.* `D5/S3/ConceptDynamics/Coding/NestedTowers/TowerCoordinates.towerShift` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is a two-sided subshift over the alphabet of tiles. The shift renumbers the layers.

**Theorem 1.13 (The coordinates are a conjugacy).**

$$\begin{aligned}&\forall (A, I : \operatorname{Type})[\operatorname{Topology}(A)][\operatorname{Discrete}(A)][\operatorname{Finite}(I)][\operatorname{DecidableEq}(I)](i_{0} : I)(q : (I \to A) \to A)(g : \operatorname{Body}(A, i_{0}) \to A \to A),\;g=\operatorname{feed}_{i_{0}, q} \Rightarrow\\&\quad \exists e \in \operatorname{Homeo}(\operatorname{TowerShift}_{i_{0}, q}, \operatorname{OrbitShift}(g)),\\&\quad \quad (\forall w \in \operatorname{TowerShift}_{i_{0}, q},\;\forall (k : \mathbb{Z}),\;e(w)_{k}=(\beta(w_{k}), q(w_{k}(i_{0}, \cdot))))\\&\quad \quad \land (\forall (b, y) \in \operatorname{OrbitShift}(g),\;e^{-1}(b, y)=\operatorname{asm}(b, y))\\&\quad \quad \land \forall w \in \operatorname{TowerShift}_{i_{0}, q},\;e(\sigma w)=\sigma(e(w))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/NestedTowers/TowerCoordinates.tower_coordinates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here $\operatorname{Homeo}(S, T)$ is the set of homeomorphisms from $S$ onto $T$. The bijection between towers and bodies with an orbit is a homeomorphism that commutes with the shift $\sigma$. Its inverse has an explicit local formula, the one that defines $\operatorname{asm}$. So the bodies of the layers $k$ and $k-1$ determine every cell of the layer $k$ except the corner $w_{k}(i_{0}, i_{0})=y_{k-1}$.

Every coordinate of either map depends on at most two consecutive layers, which gives continuity. In the language of dynamical systems, the space of towers is the space of two-sided orbits of a skew product over the full shift of bodies with fibre $A$.

**Theorem 1.14 (Towers determined by their bodies form a full shift).**

$$\begin{aligned}&\forall (A, I : \operatorname{Type})[\operatorname{Nonempty}(A)][\operatorname{Finite}(A)][\operatorname{Topology}(A)][\operatorname{Discrete}(A)][\operatorname{Finite}(I)](i_{0} : I)(q : (I \to A) \to A),\;\operatorname{InjOn}(w \mapsto (\beta(w_{k}))_{k \in \mathbb{Z}}, \{w \mid \operatorname{Tower}_{i_{0}, q}(w)\}) \Rightarrow\\&\quad \exists e \in \operatorname{Homeo}(\operatorname{TowerShift}_{i_{0}, q}, \operatorname{Body}(A, i_{0})^{\mathbb{Z}}),\\&\quad \quad (\forall w \in \operatorname{TowerShift}_{i_{0}, q},\;\forall (k : \mathbb{Z}),\;e(w)_{k}=\beta(w_{k})) \land \forall w \in \operatorname{TowerShift}_{i_{0}, q},\;e(\sigma w)=\sigma(e(w))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/NestedTowers/TowerCoordinates.exists_homeomorph_of_injOn_body` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every body sequence comes from a tower, so an injective body map is a bijection onto the full shift over the set of bodies. It acts letter by letter, hence it is a conjugacy.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/TowerCoordinates.Body`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/TowerCoordinates.IsTower`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/TowerCoordinates.assemble`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/TowerCoordinates.body`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/TowerCoordinates.bodyFibre`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/TowerCoordinates.card_body`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/TowerCoordinates.exists_homeomorph_of_injOn_body`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/TowerCoordinates.exists_injOn_body_and_nonconstant`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/TowerCoordinates.feed`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/TowerCoordinates.injOn_body_iff`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/TowerCoordinates.invOn_assemble`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/TowerCoordinates.orbitShift`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/TowerCoordinates.towerShift`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/TowerCoordinates.tower_coordinates`
- Dependency: [D5/S1/Dynamics/Symbolic/SkewProductOrbits](../../../../S1/Dynamics/Symbolic/SkewProductOrbits.md)
- Dependency: [D5/S1/Dynamics/Symbolic/SubshiftConjugacy](../../../../S1/Dynamics/Symbolic/SubshiftConjugacy.md)
