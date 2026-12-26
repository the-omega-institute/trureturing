# Conjugacy of two-sided subshifts

## Abstract

A letter-by-letter bijection between two subshifts over compact alphabets is a conjugacy, and conjugate subshifts have the same number of points of every period.

Let $X$ be a topological space, called the alphabet. The shift $\sigma$ acts on bi-infinite sequences by $(\sigma x)_{k}=x_{k+1}$. A two-sided subshift over $X$ is a closed set of sequences $x : \mathbb{Z} \to X$, in the product topology, that every power of $\sigma$ maps into itself. The full shift consists of all sequences.

Two subshifts are regarded as the same dynamical system if a homeomorphism between them respects the shift. The set of homeomorphisms from $S$ onto $T$ is written $\operatorname{Homeo}(S, T)$.

**Definition 1.1 (Conjugate subshifts).**

$$\begin{aligned}&\forall (X, Y : \operatorname{Type})[\operatorname{Topology}(X)][\operatorname{Topology}(Y)](S : \operatorname{Subshift}(X))(T : \operatorname{Subshift}(Y)),\\&\quad \operatorname{Conj}(S, T) \Leftrightarrow \exists e \in \operatorname{Homeo}(S, T),\;\forall x \in S,\;e(\sigma x)=\sigma(e(x))\end{aligned}$$

*Formalization.* `D5/S1/Dynamics/Symbolic/SubshiftConjugacy.Conjugate` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Douglas Lind and Brian Marcus (2021). *An Introduction to Symbolic Dynamics and Coding*. DOI: [10.1017/9781108899727](https://doi.org/10.1017/9781108899727). URL: <https://sites.math.washington.edu/SymbolicDynamics/toc.html>.

*Commentary.*

The homeomorphism $e$ also commutes with every power of the shift.

**Theorem 1.2 (Bijections that act letter by letter).**

$$\begin{aligned}&\forall (X, Y : \operatorname{Type})[\operatorname{Topology}(X)][\operatorname{Topology}(Y)][\operatorname{Compact}(X)][\operatorname{Hausdorff}(Y)](S : \operatorname{Subshift}(X))(T : \operatorname{Subshift}(Y))(f : X \to Y),\\&\quad \operatorname{Continuous}(f) \Rightarrow \operatorname{BijOn}(x \mapsto (f(x_{k}))_{k \in \mathbb{Z}}, S, T) \Rightarrow\\&\quad \exists e \in \operatorname{Homeo}(S, T),\;(\forall x \in S,\;\forall (k : \mathbb{Z}),\;e(x)_{k}=f(x_{k}))\\&\quad \quad \land \forall x \in S,\;e(\sigma x)=\sigma(e(x))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/SubshiftConjugacy.exists_homeomorph_of_letter` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here $\operatorname{BijOn}(h, S, T)$ says that $h$ maps $S$ bijectively onto $T$. If applying one continuous map $f$ to every letter does this, then it is a conjugacy, and nothing has to be checked about the inverse.

The set $S$ is compact as a closed subset of a product of compact spaces. A continuous bijection from a compact space to a Hausdorff space is a homeomorphism. Acting letter by letter commutes with the shift.

**Theorem 1.3 (Periodic points are counted equally).**

$$\begin{aligned}&\forall (X, Y : \operatorname{Type})[\operatorname{Topology}(X)][\operatorname{Topology}(Y)](S : \operatorname{Subshift}(X))(T : \operatorname{Subshift}(Y)),\;\operatorname{Conj}(S, T) \Rightarrow \forall (n : \mathbb{N}),\\&\quad \lvert \{x \in S \mid \forall (k : \mathbb{Z}),\;x_{k+n}=x_{k}\} \rvert=\lvert \{y \in T \mid \forall (k : \mathbb{Z}),\;y_{k+n}=y_{k}\} \rvert\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/SubshiftConjugacy.encard_periodic_of_conjugate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Douglas Lind and Brian Marcus (2021). *An Introduction to Symbolic Dynamics and Coding*. DOI: [10.1017/9781108899727](https://doi.org/10.1017/9781108899727). URL: <https://sites.math.washington.edu/SymbolicDynamics/toc.html>.

*Commentary.*

Sizes are natural numbers or infinity, so the statement also covers infinite sets of periodic points. A conjugacy commutes with $\sigma^{n}$, so it matches the sequences fixed by $\sigma^{n}$ on both sides. Different periodic counts therefore show that two subshifts are not conjugate.

## References

- Truth anchor: `D5/S1/Dynamics/Symbolic/SubshiftConjugacy.Conjugate`
- Truth anchor: `D5/S1/Dynamics/Symbolic/SubshiftConjugacy.encard_periodic_of_conjugate`
- Truth anchor: `D5/S1/Dynamics/Symbolic/SubshiftConjugacy.exists_homeomorph_of_letter`
- Dependency: [D5/S1/Dynamics/Symbolic/AlphabetFactor](AlphabetFactor.md)
