# The transfer matrix of a tower

## Abstract

The space of towers is conjugate to the edge shift of an explicit matrix, so the periodic towers are counted by traces and their zeta function is the reciprocal of a determinant.

Fix an alphabet $A$, an index set $I$ with a marked index $i_{0}$, and a map $q : (I \to A) \to A$, called the readout. A tile is a square table $t(i, j)$ of letters with rows and columns indexed by $I$. A tower is a bi-infinite sequence $(w_{k})_{k \in \mathbb{Z}}$ of tiles in which the row $i_{0}$ of each tile lists the readouts of all rows of the tile below it: $w_{k+1}(i_{0}, j)=q(w_{k}(j, \cdot))$.

The rows of a tile $t$ other than the row $i_{0}$ form its body, written $\beta(t)$; the set of all bodies is $\operatorname{Body}(A, i_{0})$. A body $b$ acts on one letter $a$ by $g_{b}(a)=q(u)$, where $u(i_{0})=a$ and $u(j)=q(b(j, \cdot))$ for $j \neq i_{0}$; this map $g$ is called $\operatorname{feed}_{i_{0}, q}$.

Let the alphabet and the index set be finite and let $N=\lvert A \rvert^{m(m-1)}$ be the number of bodies, where $m$ is the number of indices. The matrix below counts how many bodies move one letter to another. It contains all information about the space of towers as a dynamical system.

Square brackets list standing assumptions. Writing $[\operatorname{DecidableEq}(I)]$ means that one can decide whether two elements of $I$ are equal, and similarly for $A$; in ordinary mathematics this is always so.

**Definition 1.1 (The transfer matrix).**

$$\begin{aligned}&\forall (A, B : \operatorname{Type})(g : B \to A \to A)(a, c : A),\;\operatorname{M}(g)_{a, c}=\lvert \{b \in B \mid g_{b}(a)=c\} \rvert\end{aligned}$$

*Formalization.* `D5/S3/ConceptDynamics/Coding/NestedTowers/EdgeShift.transfer` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Douglas Lind and Brian Marcus (2021). *An Introduction to Symbolic Dynamics and Coding*. DOI: [10.1017/9781108899727](https://doi.org/10.1017/9781108899727). URL: <https://sites.math.washington.edu/SymbolicDynamics/toc.html>.

*Commentary.*

The entry in row $a$ and column $c$ is the number of letters $b$ whose map sends $a$ to $c$.

**Definition 1.2 (The edge shift of a matrix).**

$$\begin{aligned}&\forall (A : \operatorname{Type})[\operatorname{Topology}(A)][\operatorname{Discrete}(A)](M : A \to A \to \mathbb{N}),\\&\quad \operatorname{X}(M)=\{e : \mathbb{Z} \to \{(a, c, i) \mid a, c \in A,\;i \in \mathbb{N},\;i < M_{a, c}\} \mid \forall (k : \mathbb{Z}),\;\operatorname{end}(e_{k})=\operatorname{start}(e_{k+1})\}\end{aligned}$$

*Formalization.* `D5/S3/ConceptDynamics/Coding/NestedTowers/EdgeShift.edgeShift` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Douglas Lind and Brian Marcus (2021). *An Introduction to Symbolic Dynamics and Coding*. DOI: [10.1017/9781108899727](https://doi.org/10.1017/9781108899727). URL: <https://sites.math.washington.edu/SymbolicDynamics/toc.html>.

*Commentary.*

Draw $M_{a, c}$ arrows from $a$ to $c$. The triple $(a, c, i)$ is the arrow with number $i$, its start is $a$ and its end is $c$. The edge shift consists of the bi-infinite paths along the arrows.

**Theorem 1.3 (Towers are paths in a finite graph).**

$$\begin{aligned}&\forall (A, I : \operatorname{Type})[\operatorname{Finite}(A)][\operatorname{Topology}(A)][\operatorname{Discrete}(A)][\operatorname{Finite}(I)][\operatorname{DecidableEq}(I)](i_{0} : I)(q : (I \to A) \to A)(g : \operatorname{Body}(A, i_{0}) \to A \to A),\;g=\operatorname{feed}_{i_{0}, q} \Rightarrow\\&\quad \operatorname{Conj}(\operatorname{TowerShift}_{i_{0}, q}, \operatorname{X}(\operatorname{M}(g))) \land \forall (a : A),\;\sum_{c \in A} \operatorname{M}(g)_{a, c}=\lvert \operatorname{Body}(A, i_{0}) \rvert\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/NestedTowers/EdgeShift.conjugate_towerShift_edgeShift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Douglas Lind and Brian Marcus (2021). *An Introduction to Symbolic Dynamics and Coding*. DOI: [10.1017/9781108899727](https://doi.org/10.1017/9781108899727). URL: <https://sites.math.washington.edu/SymbolicDynamics/toc.html>.

*Commentary.*

The statement $\operatorname{Conj}(S, T)$ says that two subshifts are conjugate: a homeomorphism between them commutes with the shift. The space of all towers is written $\operatorname{TowerShift}_{i_{0}, q}$. A tower becomes a path whose vertices are the hidden letters and whose arrows are the bodies.

Every body acts on every letter, so exactly $N$ arrows leave each vertex.

**Theorem 1.4 (Periodic towers and the zeta function).**

$$\begin{aligned}&\forall (A, I : \operatorname{Type})[\operatorname{Finite}(A)][\operatorname{DecidableEq}(A)][\operatorname{Finite}(I)][\operatorname{DecidableEq}(I)](i_{0} : I)(q : (I \to A) \to A)(g : \operatorname{Body}(A, i_{0}) \to A \to A),\;g=\operatorname{feed}_{i_{0}, q} \Rightarrow\\&\quad (\forall (n : \mathbb{N}),\;1 \leq n \Rightarrow \lvert \{w \mid \operatorname{Tower}_{i_{0}, q}(w) \land \forall (k : \mathbb{Z}),\;w_{k+n}=w_{k}\} \rvert=\operatorname{tr}(\operatorname{M}(g)^{n}))\\&\quad \land \forall (z : \mathbb{C}),\;\lvert z \rvert < \lvert \operatorname{Body}(A, i_{0}) \rvert^{-1} \Rightarrow \exists (S : \mathbb{C}),\\&\quad \quad \sum_{n=1}^{\infty} \frac{1}{n}\lvert \{w \mid \operatorname{Tower}_{i_{0}, q}(w) \land \forall (k : \mathbb{Z}),\;w_{k+n}=w_{k}\} \rvert z^{n}=S \land \exp(S)=\frac{1}{\operatorname{det}(1-z\operatorname{M}(g))}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/NestedTowers/EdgeShift.zeta_towers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Rufus Bowen and Oscar E. Lanford III (1970). *Zeta functions of restrictions of the shift transformation*. URL: <https://people.math.harvard.edu/~knill/history/lanford/papers/BowenLanford.pdf>.

*Acknowledgement.* Douglas Lind and Brian Marcus (2021). *An Introduction to Symbolic Dynamics and Coding*. DOI: [10.1017/9781108899727](https://doi.org/10.1017/9781108899727). URL: <https://sites.math.washington.edu/SymbolicDynamics/toc.html>.

*Commentary.*

A tower of period $n$ corresponds to a closed path of length $n$, and the closed paths of length $n$ are counted by the trace of the $n$-th power of the matrix.

The exponential of the series $\sum_{n \geq 1} p_{n}z^{n}/n$ built from the numbers $p_{n}$ of periodic points is the zeta function of the system. The rows of the matrix sum to $N$, so all eigenvalues have absolute value at most $N$ and the series converges for $\lvert z \rvert < 1/N$. Summing $-\log(1-\lambda z)$ over the eigenvalues $\lambda$ gives the determinant. This is the formula of Bowen and Lanford.

**Theorem 1.5 (Comparison with full shifts).**

$$\begin{aligned}&\forall (A, I : \operatorname{Type})[\operatorname{Nonempty}(A)][\operatorname{Finite}(A)][\operatorname{DecidableEq}(A)][\operatorname{Topology}(A)][\operatorname{Discrete}(A)][\operatorname{Finite}(I)][\operatorname{DecidableEq}(I)](i_{0} : I)(q : (I \to A) \to A)(g : \operatorname{Body}(A, i_{0}) \to A \to A)(N : \mathbb{N}),\;g=\operatorname{feed}_{i_{0}, q} \Rightarrow N=\lvert \operatorname{Body}(A, i_{0}) \rvert \Rightarrow\\&\quad (\forall (R : \mathbb{N}),\;\operatorname{Conj}(\operatorname{TowerShift}_{i_{0}, q}, \{1, ..., R\}^{\mathbb{Z}}) \Rightarrow\\&\quad \quad R=N \land (\forall (n : \mathbb{N}),\;1 \leq n \Rightarrow \operatorname{tr}(\operatorname{M}(g)^{n})=N^{n}) \land \operatorname{det}(x-\operatorname{M}(g))=x^{\lvert A \rvert-1}(x-N))\\&\quad \land ((\forall (a, c, d : A),\;\operatorname{M}(g)_{a, d}=\operatorname{M}(g)_{c, d}) \lor \operatorname{InjOn}(w \mapsto (\beta(w_{k}))_{k \in \mathbb{Z}}, \{w \mid \operatorname{Tower}_{i_{0}, q}(w)\})\\&\quad \quad \Rightarrow \operatorname{Conj}(\operatorname{TowerShift}_{i_{0}, q}, \{1, ..., N\}^{\mathbb{Z}}))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/NestedTowers/EdgeShift.conjugate_fullShift_conditions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Douglas Lind and Brian Marcus (2021). *An Introduction to Symbolic Dynamics and Coding*. DOI: [10.1017/9781108899727](https://doi.org/10.1017/9781108899727). URL: <https://sites.math.washington.edu/SymbolicDynamics/toc.html>.

*Commentary.*

The full shift on $R$ symbols consists of all bi-infinite sequences of these symbols. If the towers are conjugate to it, then $R$ is the number of bodies, all traces are powers of $N$ and the characteristic polynomial, an identity of polynomials in $x$ with integer coefficients, has no eigenvalue except $N$ and zero.

In the other direction two conditions are sufficient: all rows of the matrix agree, or the bodies determine the tower, that is, the map that takes a tower to its bodies is injective. For an alphabet with more than two letters it is not claimed that the necessary condition on the polynomial is sufficient.

Conjugate subshifts have equally many points of each period, and the full shift on $R$ symbols has $R^{n}$ points of period $n$. Traces of all powers determine the eigenvalues. If all rows agree, the arrows can be labelled with $N$ symbols so that a label shows the end of its arrow and every label occurs exactly once at each start. Then two consecutive labels determine an arrow, and every sequence of labels occurs.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/EdgeShift.conjugate_fullShift_conditions`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/EdgeShift.conjugate_towerShift_edgeShift`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/EdgeShift.edgeShift`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/EdgeShift.transfer`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/EdgeShift.zeta_towers`
- Dependency: [D5/S3/ConceptDynamics/Coding/NestedTowers/TowerCoordinates](TowerCoordinates.md)
- Dependency: [D5/S3/Zeros/GRH/Lib/GaloisRep/Pseudocharacter/FibreSum](../../../Zeros/GRH/Lib/GaloisRep/Pseudocharacter/FibreSum.md)
