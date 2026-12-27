# Counting stacks of consecutive layers

## Abstract

The number of stacks of consecutive layers that occur in towers of tiles is given by an exact formula for every readout, and the entropy per layer does not depend on the readout.

Fix an alphabet $A$, an index set $I$ with a marked index $i_{0}$, and a map $q : (I \to A) \to A$, called the readout. A tile is a square table $t(i, j)$ of letters with rows and columns indexed by $I$. A tower is a bi-infinite sequence $(w_{k})_{k \in \mathbb{Z}}$ of tiles in which the row $i_{0}$ of each tile lists the readouts of all rows of the tile below it: $w_{k+1}(i_{0}, j)=q(w_{k}(j, \cdot))$.

How many different stacks of $L$ consecutive layers occur in towers? The bodies, that is the rows other than $i_{0}$, are free. They form the set $\operatorname{Body}(A, i_{0})$ and give $N^{L}$ choices, where $N=\lvert A \rvert^{m(m-1)}$ and $m$ is the number of indices. In addition the window of the lowest layer shows some information about the layers below the stack. The formula measures this information exactly.

**Definition 1.1 (Stacks that occur in towers).**

$$\begin{aligned}&\forall (A, I : \operatorname{Type})(i_{0} : I)(q : (I \to A) \to A)(L : \mathbb{N}),\\&\quad \operatorname{Stacks}_{i_{0}, q}(L)=\{(w_{k}, w_{k+1}, ..., w_{k+L-1}) \mid \operatorname{Tower}_{i_{0}, q}(w),\;k \in \mathbb{Z}\}\end{aligned}$$

*Formalization.* `D5/S3/ConceptDynamics/Coding/NestedTowers/LayerStacks.layerStacks` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Here $w$ runs over all towers for the readout $q$.

**Definition 1.2 (One step of the corner letter).**

$$\begin{aligned}&\forall (A, I : \operatorname{Type})(i_{0} : I)(q : (I \to A) \to A)(S : \operatorname{Set}(A)),\\&\quad \operatorname{coarse}_{i_{0}, q}(S)=\{q(u) \mid u : I \to A,\;u(i_{0}) \in S,\;\forall (j : I),\;j \neq i_{0} \Rightarrow u(j) \in q(A^{I})\}\end{aligned}$$

*Formalization.* `D5/S3/ConceptDynamics/Coding/NestedTowers/LayerStacks.coarseStep` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A window contains readouts, so away from the corner its letters lie in the image $q(A^{I})$ of the readout. If the corner letter lies in $S$, the possible readouts of the window form this set.

**Definition 1.3 (Persistent letters).**

$$\begin{aligned}&\forall (A, I : \operatorname{Type})(i_{0} : I)(q : (I \to A) \to A),\;\operatorname{P}_{i_{0}, q}=\{a \in A \mid \forall (n : \mathbb{N}),\;a \in \operatorname{coarse}_{i_{0}, q}^{n}(A)\}\end{aligned}$$

*Formalization.* `D5/S3/ConceptDynamics/Coding/NestedTowers/LayerStacks.persistentLetters` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

These letters survive every number of steps. They are the letters that a hidden corner can have with an infinite past below it.

**Theorem 1.4 (The number of stacks and the entropy).**

$$\begin{aligned}&\forall (A, I : \operatorname{Type})[\operatorname{Finite}(A)][\operatorname{Finite}(I)](i_{0} : I)(q : (I \to A) \to A)(m, N : \mathbb{N}),\;m=\lvert I \rvert \Rightarrow N=\lvert \operatorname{Body}(A, i_{0}) \rvert \Rightarrow\\&\quad (\forall (L : \mathbb{N}),\;1 \leq L \Rightarrow \lvert \operatorname{Stacks}_{i_{0}, q}(L) \rvert=\lvert \operatorname{P}_{i_{0}, q} \rvert \lvert q(A^{I}) \rvert^{m-1}N^{L})\\&\quad \land (\operatorname{Nonempty}(A) \Rightarrow \operatorname{P}_{i_{0}, q} \neq \varnothing \land \forall (L : \mathbb{N}),\;1 \leq L \Rightarrow\\&\quad \quad N^{L} \leq \lvert \operatorname{Stacks}_{i_{0}, q}(L) \rvert \land \lvert \operatorname{Stacks}_{i_{0}, q}(L) \rvert \leq \lvert A \rvert^{m}N^{L}\\&\quad \quad \land (\lvert \operatorname{Stacks}_{i_{0}, q}(L) \rvert=\lvert A \rvert^{m}N^{L} \Leftrightarrow \operatorname{Surjective}(q)))\\&\quad \land \lim_{L \to \infty} \frac{\log \lvert \operatorname{Stacks}_{i_{0}, q}(L) \rvert}{L}=m(m-1)\log \lvert A \rvert\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/NestedTowers/LayerStacks.ncard_layerStacks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The three factors have a direct meaning. The lowest window has $m-1$ entries away from the corner, each an arbitrary value of $q$. Its corner is an arbitrary persistent letter. The $L$ bodies are arbitrary. All other cells follow.

For example, let $A=\{0, 1\}$, let $m=8$ and let the readout say whether a row is full. Every letter is a value of the readout and is persistent, so there are $2^{8}2^{56L}$ stacks of $L$ layers.

Hence a stack of $L$ layers carries between $L$ times $\log N$ and this amount plus $m \log \lvert A \rvert$, whatever the readout is. The limit in the last row is the topological entropy per layer of the space of towers.

A given window corner is a possible hidden letter exactly if it lies in all sets of states allowed by the finite pasts. The bodies below the stack are free, so any readouts can be prescribed for their rows, and the allowed sets are the iterates of the coarse step.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/LayerStacks.coarseStep`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/LayerStacks.layerStacks`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/LayerStacks.ncard_layerStacks`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/LayerStacks.persistentLetters`
- Dependency: [D5/S3/ConceptDynamics/Coding/NestedTowers/TowerCoordinates](TowerCoordinates.md)
