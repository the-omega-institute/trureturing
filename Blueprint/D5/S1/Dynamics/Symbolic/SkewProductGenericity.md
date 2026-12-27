# How many orbits a typical letter sequence carries

## Abstract

Among all letter sequences, those that carry the least possible number of orbits form a dense G-delta set and have full probability for independent letters.

Let $A$ be a finite set of states and let each letter $c$ of a set $B$ act on it by a map $g_{c} : A \to A$. An orbit over a bi-infinite letter sequence $b$ is a sequence $y : \mathbb{Z} \to A$ with $y_{k+1}=g_{b_{k}}(y_{k})$ for all $k$, and $\operatorname{Orb}_{g}(b)$ is the set of these orbits. For a word $u$ let $g_{u}$ be the composite of its maps, and let $\operatorname{r}(g)$ be the least number of values of any such composite. Every letter sequence carries at least $\operatorname{r}(g)$ and at most $\lvert A \rvert$ orbits.

This page shows that the least number is the typical one, both in the sense of topology and in the sense of probability.

**Theorem 1.1 (The least number is topologically generic).**

$$\begin{aligned}&\forall (A, B : \operatorname{Type})[\operatorname{Finite}(A)][\operatorname{Topology}(B)][\operatorname{Discrete}(B)](g : B \to A \to A),\\&\quad \operatorname{IsGdelta}(\{b : \mathbb{Z} \to B \mid \lvert \operatorname{Orb}_{g}(b) \rvert=\operatorname{r}(g)\})\\&\quad \land \operatorname{Dense}(\{b : \mathbb{Z} \to B \mid \lvert \operatorname{Orb}_{g}(b) \rvert=\operatorname{r}(g)\})\\&\quad \land (\operatorname{Nonempty}(B) \Rightarrow (\operatorname{Dense}(\{b : \mathbb{Z} \to B \mid \lvert \operatorname{Orb}_{g}(b) \rvert=\lvert A \rvert\}) \Leftrightarrow \exists (c : B),\;\operatorname{Bijective}(g_{c})))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/SkewProductGenericity.isGδ_and_dense_minimal_orbits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Douglas Lind and Brian Marcus (2021). *An Introduction to Symbolic Dynamics and Coding*. DOI: [10.1017/9781108899727](https://doi.org/10.1017/9781108899727). URL: <https://sites.math.washington.edu/SymbolicDynamics/toc.html>.

*Commentary.*

The letters carry the discrete topology and the sequences the product topology, so two sequences are close if they agree on a long interval around zero. A G-delta set is a countable intersection of open sets, written $\operatorname{IsGdelta}$. The sequences with the largest possible number of orbits are also dense exactly if some letter acts as a bijection. For this last clause there must be a letter at all, because the empty set is dense in an empty space.

A sequence carries $\operatorname{r}(g)$ orbits exactly when words with $\operatorname{r}(g)$ values occur below every position. For each position this is an open condition. It is dense because such a word can be inserted far in the past without changing a given finite window. For the last clause one replaces the far past by the bijective letter. Conversely, a sequence with $\lvert A \rvert$ orbits has only bijective letters below some position.

**Theorem 1.2 (The least number is almost sure).**

$$\begin{aligned}&\forall (A, B : \operatorname{Type})[\operatorname{Finite}(A)][\operatorname{MeasurableSpace}(B)][\operatorname{MeasurableSingletons}(B)](g : B \to A \to A)\\&\quad (\nu : \operatorname{Measure}(B))[\operatorname{Probability}(\nu)],\\&\quad (\exists (u : \operatorname{List}(B)),\;\lvert g_{u}(A) \rvert=\operatorname{r}(g) \land \forall (c \in u),\;\nu(\{c\}) \neq 0) \Rightarrow\\&\quad \nu^{\mathbb{Z}}(\{b : \mathbb{Z} \to B \mid \lvert \operatorname{Orb}_{g}(b) \rvert \neq \operatorname{r}(g)\})=0\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/SkewProductGenericity.ae_ncard_orbits_eq_minRank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Douglas Lind and Brian Marcus (2021). *An Introduction to Symbolic Dynamics and Coding*. DOI: [10.1017/9781108899727](https://doi.org/10.1017/9781108899727). URL: <https://sites.math.washington.edu/SymbolicDynamics/toc.html>.

*Commentary.*

The letters are chosen independently with the common law $\nu$, and $\nu^{\mathbb{Z}}$ is the product measure. Some word with $\operatorname{r}(g)$ values must use only letters of positive probability. This holds in particular if every letter has positive probability, as for the uniform law on a finite set. Some such condition is needed: if one letter has probability one and acts as the identity, almost every sequence carries $\lvert A \rvert$ orbits, whatever the other letters do.

Such a word has positive probability at any given place. By the second Borel-Cantelli lemma, applied to disjoint places, it occurs infinitely often in the past with probability one.

## References

- Truth anchor: `D5/S1/Dynamics/Symbolic/SkewProductGenericity.ae_ncard_orbits_eq_minRank`
- Truth anchor: `D5/S1/Dynamics/Symbolic/SkewProductGenericity.isGδ_and_dense_minimal_orbits`
- Dependency: [D5/S1/Dynamics/Symbolic/SkewProductOrbits](SkewProductOrbits.md)
