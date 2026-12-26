# Orbits driven by a bi-infinite sequence of maps

## Abstract

The bi-infinite orbits of finitely many states under a bi-infinite sequence of maps are finite in number, their number is computed exactly, and at most one orbit exists for every sequence exactly when all long composites are constant.

A machine has a finite set $A$ of states. Each letter $c$ of a second set $B$ acts on the states by a map $g_{c} : A \to A$. A bi-infinite sequence $b=(..., b_{-1}, b_{0}, b_{1}, ...)$ of letters is applied one after the other, without a beginning. Which bi-infinite sequences of states are possible, and how many are there?

For example, let $A=\{0, 1\}$ and let the letters be the identity and the constant map with value $0$. If the constant map occurs arbitrarily far in the past, then every state is known, so there is one orbit. If all letters below some position are the identity, then the state in the far past is free, so there are two orbits.

**Definition 1.1 (The composite map of a word).**

$$\begin{aligned}&\forall (A, B : \operatorname{Type})(g : B \to A \to A)(a : A),\;g_{[]}(a)=a\\&\quad \land \forall (u : \operatorname{List}(B))(c : B),\;g_{u+[c]}(a)=g_{c}(g_{u}(a))\end{aligned}$$

*Formalization.* `D5/S1/Dynamics/Symbolic/SkewProductOrbits.wordMap` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A word is a finite list $u=[u_{1}, ..., u_{n}]$ of letters. The map $g_{u}$ applies $g_{u_{1}}$ first and $g_{u_{n}}$ last. The empty word $[]$ acts as the identity, and the plus sign joins lists.

**Definition 1.2 (A finite piece of a letter sequence).**

$$\begin{aligned}&\forall (B : \operatorname{Type})(b : \mathbb{Z} \to B)(l : \mathbb{Z})(n : \mathbb{N}),\;b[l, n]=[b_{l}, b_{l+1}, ..., b_{l+n-1}]\end{aligned}$$

*Formalization.* `D5/S1/Dynamics/Symbolic/SkewProductOrbits.block` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is the word of length $n$ that starts at position $l$.

**Definition 1.3 (Orbits over a letter sequence).**

$$\begin{aligned}&\forall (A, B : \operatorname{Type})(g : B \to A \to A)(b : \mathbb{Z} \to B),\\&\quad \operatorname{Orb}_{g}(b)=\{y : \mathbb{Z} \to A \mid \forall (k : \mathbb{Z}),\;y_{k+1}=g_{b_{k}}(y_{k})\}\end{aligned}$$

*Formalization.* `D5/S1/Dynamics/Symbolic/SkewProductOrbits.orbits` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Douglas Lind and Brian Marcus (2021). *An Introduction to Symbolic Dynamics and Coding*. DOI: [10.1017/9781108899727](https://doi.org/10.1017/9781108899727). URL: <https://sites.math.washington.edu/SymbolicDynamics/toc.html>.

*Commentary.*

An orbit records the state at every integer time. There is no first state, so an orbit is not determined by an initial value.

**Definition 1.4 (The states that every finite past allows).**

$$\begin{aligned}&\forall (A, B : \operatorname{Type})(g : B \to A \to A)(b : \mathbb{Z} \to B)(k : \mathbb{Z}),\\&\quad \operatorname{E}_{g}(b, k)=\{a \in A \mid \forall (n : \mathbb{N}),\;a \in g_{b[k-n, n]}(A)\}\end{aligned}$$

*Formalization.* `D5/S1/Dynamics/Symbolic/SkewProductOrbits.pastImage` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The set $g_{b[k-n, n]}(A)$ contains the states that can occur at time $k$ if the machine is started $n$ steps earlier in an arbitrary state. These sets shrink as $n$ grows.

**Definition 1.5 (The least number of values of a composite).**

$$\begin{aligned}&\forall (A, B : \operatorname{Type})(g : B \to A \to A),\;\operatorname{r}(g)=\min \{\lvert g_{u}(A) \rvert \mid u \in \operatorname{List}(B)\}\end{aligned}$$

*Formalization.* `D5/S1/Dynamics/Symbolic/SkewProductOrbits.minRank` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The minimum runs over all words, including the empty word, whose image is $A$ itself. By convention an infinite image has size zero; below, $A$ is finite.

**Theorem 1.6 (Extending a point in both directions).**

$$\begin{aligned}&\forall (A : \operatorname{Type})(S : \mathbb{Z} \to \operatorname{Set}(A))(R : \mathbb{Z} \to A \to A \to \operatorname{Prop}),\\&\quad (\forall (k : \mathbb{Z}),\;\forall a \in S_{k},\;\exists c \in S_{k+1},\;R_{k}(a, c))\\&\quad \Rightarrow (\forall (k : \mathbb{Z}),\;\forall c \in S_{k+1},\;\exists a \in S_{k},\;R_{k}(a, c))\\&\quad \Rightarrow \forall (m : \mathbb{Z}),\;\forall a \in S_{m},\;\exists (y : \mathbb{Z} \to A),\\&\quad \quad y_{m}=a \land \forall (k : \mathbb{Z}),\;y_{k} \in S_{k} \land R_{k}(y_{k}, y_{k+1})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/SkewProductOrbits.exists_biinfinite` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose every point of $S_{k}$ has a related point in $S_{k+1}$, and every point of $S_{k+1}$ is related to a point of $S_{k}$. Then every point of every $S_{m}$ lies on a related bi-infinite sequence.

Starting from $a$, successors are chosen one after the other to the right and predecessors to the left. The set $A$ may be infinite.

**Theorem 1.7 (The number of orbits).**

$$\begin{aligned}&\forall (A, B : \operatorname{Type})[\operatorname{Finite}(A)](g : B \to A \to A)(b : \mathbb{Z} \to B),\\&\quad \operatorname{Finite}(\operatorname{Orb}_{g}(b))\\&\quad \land (\forall (k : \mathbb{Z}),\;\operatorname{E}_{g}(b, k)=\{y_{k} \mid y \in \operatorname{Orb}_{g}(b)\})\\&\quad \land \lvert \operatorname{Orb}_{g}(b) \rvert=\max \{\lvert \operatorname{E}_{g}(b, k) \rvert \mid k \in \mathbb{Z}\}\\&\quad \land (1 \leq \operatorname{r}(g) \Leftrightarrow A \neq \varnothing)\\&\quad \land \operatorname{r}(g) \leq \lvert \operatorname{Orb}_{g}(b) \rvert \land \lvert \operatorname{Orb}_{g}(b) \rvert \leq \lvert A \rvert\\&\quad \land (\lvert \operatorname{Orb}_{g}(b) \rvert=\operatorname{r}(g) \Leftrightarrow \forall (K : \mathbb{Z}),\;\exists (l : \mathbb{Z})(n : \mathbb{N}),\\&\quad \quad l+n \leq K \land \lvert g_{b[l, n]}(A) \rvert=\operatorname{r}(g))\\&\quad \land (\lvert \operatorname{Orb}_{g}(b) \rvert=\lvert A \rvert \Leftrightarrow \exists (m : \mathbb{Z}),\;\forall (k : \mathbb{Z}),\;k < m \Rightarrow \operatorname{Bijective}(g_{b_{k}}))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/SkewProductOrbits.ncard_orbits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Douglas Lind and Brian Marcus (2021). *An Introduction to Symbolic Dynamics and Coding*. DOI: [10.1017/9781108899727](https://doi.org/10.1017/9781108899727). URL: <https://sites.math.washington.edu/SymbolicDynamics/toc.html>.

*Commentary.*

The set $\operatorname{E}_{g}(b, k)$ consists exactly of the states that orbits take at time $k$, and the number of orbits is the largest size of these sets. If $A$ is nonempty, there is at least one orbit over every sequence. The smallest possible number $\operatorname{r}(g)$ is attained exactly when words with $\operatorname{r}(g)$ values occur arbitrarily far in the past. The largest possible number $\lvert A \rvert$ is attained exactly when all maps below some position are bijections.

A finite decreasing sequence of sets becomes constant, so $g_{b_{k}}$ maps $\operatorname{E}_{g}(b, k)$ onto $\operatorname{E}_{g}(b, k+1)$. By the previous theorem every point of $\operatorname{E}_{g}(b, k)$ lies on an orbit. The sizes of these sets decrease with $k$ and are therefore constant for all sufficiently negative $k$. Two orbits that agree at one time agree at all later times, so different orbits differ in the far past, and there the states at one time count them.

In symbolic dynamics the map from orbits to letter sequences is a right-resolving code, and $\operatorname{r}(g)$ is its generic number of preimages.

**Theorem 1.8 (When the far past is forgotten).**

$$\begin{aligned}&\forall (A, B : \operatorname{Type})[\operatorname{Finite}(A)](g : B \to A \to A)(n : \mathbb{N}),\;\lvert A \rvert-1 \leq n \Rightarrow\\&\quad ((\forall (b : \mathbb{Z} \to B),\;\lvert \operatorname{Orb}_{g}(b) \rvert \leq 1) \Leftrightarrow\\&\quad \quad \forall (u : \operatorname{List}(B)),\;\lvert u \rvert=n \Rightarrow \forall (a, c : A),\;g_{u}(a)=g_{u}(c))\\&\quad \land ((\forall (b : \mathbb{Z} \to B),\;\lvert \operatorname{Orb}_{g}(b) \rvert \leq 1) \Leftrightarrow\\&\quad \quad \forall (b, b' : \mathbb{Z} \to B)(y, y' : \mathbb{Z} \to A),\;y \in \operatorname{Orb}_{g}(b) \Rightarrow y' \in \operatorname{Orb}_{g}(b') \Rightarrow \forall (k : \mathbb{Z}),\\&\quad \quad \quad (\forall (j : \mathbb{Z}),\;k-\lvert A \rvert < j \land j < k \Rightarrow b_{j}=b'_{j}) \Rightarrow y_{k}=y'_{k})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/SkewProductOrbits.forall_subsingleton_orbits_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* M. Perles and M. O. Rabin and E. Shamir (1963). *The Theory of Definite Automata*. DOI: [10.1109/PGEC.1963.263534](https://doi.org/10.1109/PGEC.1963.263534).

*Commentary.*

No letter sequence carries two orbits exactly when every composite of $n$ maps is constant. The test may be made with any length $n \geq \lvert A \rvert-1$, in particular with $n=\lvert A \rvert-1$. In that case the state at time $k$ is a function of the last $\lvert A \rvert-1$ letters, although the condition on the left speaks of the infinite past.

Call two states equivalent at stage $n$ if every composite of $n$ maps sends them to the same state. The relation at stage $n+1$ is determined by the relation at stage $n$, so the number of classes decreases strictly until it is constant. This takes at most $\lvert A \rvert-1$ stages. If two states were never merged, a compactness argument would give a letter sequence with two orbits.

An automaton whose state depends only on a bounded number of recent inputs is called definite. The bound $\lvert A \rvert-1$ belongs to the classical theory of definite automata.

## References

- Truth anchor: `D5/S1/Dynamics/Symbolic/SkewProductOrbits.block`
- Truth anchor: `D5/S1/Dynamics/Symbolic/SkewProductOrbits.exists_biinfinite`
- Truth anchor: `D5/S1/Dynamics/Symbolic/SkewProductOrbits.forall_subsingleton_orbits_iff`
- Truth anchor: `D5/S1/Dynamics/Symbolic/SkewProductOrbits.minRank`
- Truth anchor: `D5/S1/Dynamics/Symbolic/SkewProductOrbits.ncard_orbits`
- Truth anchor: `D5/S1/Dynamics/Symbolic/SkewProductOrbits.orbits`
- Truth anchor: `D5/S1/Dynamics/Symbolic/SkewProductOrbits.pastImage`
- Truth anchor: `D5/S1/Dynamics/Symbolic/SkewProductOrbits.wordMap`
