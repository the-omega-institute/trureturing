# Pairs of Points under an Affine Group

## Abstract

The orbits of an affine group on ordered pairs of points correspond to the orbits of its linear part on the differences. This gives the sizes and the number of the orbits and all invariant functions of a pair.

Let $H$ be a group that acts on a group $V$ by automorphisms, for example a group of invertible matrices acting on column vectors. The affine maps $w \mapsto hw + t$ with $h \in H$ and $t \in V$ are permutations of $V$. When does one of these maps send a pair $(x, y)$ to a second pair $(x', y')$? How many pairs can be reached from a given pair? Which functions of a pair do not change under any of these maps?

The group $V$ is written additively. It need not be commutative, so the order of the terms in a sum matters. The group of all permutations of $V$ is $\operatorname{Perm}(V)$. It acts on pairs by $g(x, y) = (g(x), g(y))$. If a group $G$ acts on a set $X$, then $\operatorname{orbit}(G, x)$ is the set of all $gx$ and $\operatorname{orbits}(G, X)$ is the set of all orbits. The number of elements of a set $X$ is $\lvert X \rvert$. It is read as $0$ if $X$ is infinite.

**Definition 1.1 (The affine group with a given linear part).**

$$\begin{aligned}&\forall(H, V : \operatorname{Type})\;[\operatorname{Group}(H)]\;[\operatorname{AddGroup}(V)]\;[\operatorname{DistribMulAction}(H, V)],\\&\quad \operatorname{Aff}(H, V) = \{ g \in \operatorname{Perm}(V) \mid \exists h \in H, \;\exists t \in V, \;\forall w \in V, \;g(w) = hw + t \}\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/GroupActions/AffinePairs/DifferenceOrbits.affineGroup` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The set is closed under composition and inversion because $h(w + t) = hw + ht$. It contains all translations.

**Theorem 1.2 (Two pairs in one orbit).**

$$\begin{aligned}&\forall(H, V : \operatorname{Type})\;[\operatorname{Group}(H)]\;[\operatorname{AddGroup}(V)]\;[\operatorname{DistribMulAction}(H, V)](x, y, x', y' \in V),\\&\quad (x', y') \in \operatorname{orbit}(\operatorname{Aff}(H, V), (x, y)) \Leftrightarrow x' - y' \in \operatorname{orbit}(H, x - y)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupActions/AffinePairs/DifferenceOrbits.mem_orbit_pair_iff` (`✓ std3`). ∎

*Citation.* Attila Maróti, Saveliy V. Skresanov (2022). *Bounds for the diameters of orbital graphs of affine groups*. DOI: [10.48550/arXiv.2205.03593](https://doi.org/10.48550/arXiv.2205.03593). URL: <https://arxiv.org/abs/2205.03593v1>.

*Commentary.*

This criterion is well known. Maróti and Skresanov record it for finite primitive affine groups, where $V$ is a vector space over a prime field. It holds without any condition on $H$ and $V$.

A map $w \mapsto hw + t$ changes the difference $x - y$ to $h(x - y)$. Conversely let $x' - y' = h(x - y)$. Then the map $w \mapsto hw + (- hx + x')$ sends $x$ to $x'$ and $y$ to $y'$.

**Theorem 1.3 (Three counts).**

$$\begin{aligned}&\forall(H, V : \operatorname{Type})\;[\operatorname{Group}(H)]\;[\operatorname{AddGroup}(V)]\;[\operatorname{DistribMulAction}(H, V)],\\&\quad \lvert \operatorname{Aff}(H, V) \rvert \cdot \lvert \ker(H \to \operatorname{Perm}(V)) \rvert = \lvert H \rvert \cdot \lvert V \rvert\\&\quad \land \;(\forall x, y \in V, \;\lvert \operatorname{orbit}(\operatorname{Aff}(H, V), (x, y)) \rvert = \lvert V \rvert \cdot \lvert \operatorname{orbit}(H, x - y) \rvert )\\&\quad \land \;\lvert \operatorname{orbits}(\operatorname{Aff}(H, V), V \times V) \rvert = \lvert \operatorname{orbits}(H, V) \rvert\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupActions/AffinePairs/DifferenceOrbits.affineGroup_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The kernel consists of the elements of $H$ that fix every point of $V$. If only $1$ does so, the affine group has $\lvert H \rvert \cdot \lvert V \rvert$ elements.

A pair is determined by its second entry, which is arbitrary, and by its difference. By the criterion the difference runs through one orbit of $H$. This gives the second line and the third line.

**Theorem 1.4 (Invariant functions of a pair).**

$$\begin{aligned}&\forall(H, V : \operatorname{Type})\;[\operatorname{Group}(H)]\;[\operatorname{AddGroup}(V)]\;[\operatorname{DistribMulAction}(H, V)](B : \operatorname{Type})(f : V \times V \to B),\\&\quad (\forall g \in \operatorname{Aff}(H, V), \;\forall x, y \in V, \;f(g(x), g(y)) = f(x, y)) \Leftrightarrow\\&\quad \quad \exists F : V \to B, \;(\forall h \in H, \;\forall d \in V, \;F(hd) = F(d)) \land \forall x, y \in V, \;f(x, y) = F(x - y)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupActions/AffinePairs/DifferenceOrbits.invariant_iff_difference` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An invariant function sees only the difference, and of the difference only its orbit under $H$. The function $F$ is given by $F(d) = f(d, 0)$.

**Theorem 1.5 (The group generated by maps with arbitrary centres).**

$$\begin{aligned}&\forall(H, V : \operatorname{Type})\;[\operatorname{Group}(H)]\;[\operatorname{AddGroup}(V)]\;[\operatorname{DistribMulAction}(H, V)](c \in H)(S \subseteq H)(g \in \operatorname{Perm}(V)),\\&\quad g \in \operatorname{closure}(\{ w \mapsto c(w - a) + a \mid a \in V \} \cup \{ w \mapsto sw \mid s \in S \}) \Leftrightarrow\\&\quad \quad \exists h \in L, \;\exists t \in \operatorname{closure}(\{ k(- ca + a) \mid k \in L, \;a \in V \}), \;\forall w \in V, \;g(w) = hw + t\\&\quad \quad \quad \operatorname{where}\;L = \operatorname{closure}(\{ c \} \cup S)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupActions/AffinePairs/DifferenceOrbits.mem_closure_recentred` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The map $w \mapsto c(w - a) + a$ applies $c$ around the centre $a$ instead of $0$. The closure of a set is the subgroup that it generates, in $\operatorname{Perm}(V)$, in $H$ or in $V$. No condition on $c$ and $S$ is needed.

If every element of $V$ has the form $- ca + a$ and if $L = H$, then the group is $\operatorname{Aff}(H, V)$. The first condition holds for finite $V$ as soon as $c$ fixes only the point $0$, because then the map $a \mapsto - ca + a$ is injective.

To find the translations, take the maps with the centres $a$ and $0$. The first one composed with the inverse of the second one is $w \mapsto w + (- ca + a)$. Conjugation with $k \in L$ turns this into the translation by $k(- ca + a)$.

**Theorem 1.6 (Linear parts without fixed vectors).**

$$\begin{aligned}&\forall(H, V : \operatorname{Type})\;[\operatorname{Group}(H)]\;[\operatorname{AddGroup}(V)]\;[\operatorname{DistribMulAction}(H, V)],\\&\quad (\forall h \in H, \;\forall v \in V, \;v \neq 0 \Rightarrow hv = v \Rightarrow h = 1) \Rightarrow [\operatorname{Finite}(V)] \Rightarrow\\&\quad \quad (\forall x, y \in V, \;x \neq y \Rightarrow \lvert \operatorname{orbit}(\operatorname{Aff}(H, V), (x, y)) \rvert = \lvert V \rvert \cdot \lvert H \rvert )\\&\quad \quad \land \;(\forall x \in V, \;\lvert \operatorname{orbit}(\operatorname{Aff}(H, V), (x, x)) \rvert = \lvert V \rvert )\\&\quad \quad \land \;\lvert \operatorname{orbits}(\operatorname{Aff}(H, V), V \times V) \rvert = 1 + \lfloor(\lvert V \rvert - 1)/\lvert H \rvert \rfloor\\&\quad \quad \land \;([\operatorname{Nontrivial}(V)] \Rightarrow \lvert \operatorname{Aff}(H, V) \rvert = \lvert V \rvert \cdot \lvert H \rvert )\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupActions/AffinePairs/DifferenceOrbits.affineGroup_counts_of_free` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The hypothesis holds if $H$ consists of nonzero scalars and $V$ is a vector space. The orbit of a vector $v \neq 0$ under $H$ then has $\lvert H \rvert$ elements, so $\lvert H \rvert$ divides $\lvert V \rvert - 1$ if $V \neq 0$. One orbit of pairs is the diagonal. If $H$ is the group of all nonzero scalars, the other orbits correspond to the lines through $0$, that is, to the points of the projective space.

For $V \neq 0$ the group has as many elements as the orbit of a pair of different points. So exactly one map of the group sends such a pair to a given pair of the same orbit.

## References

- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/DifferenceOrbits.affineGroup`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/DifferenceOrbits.affineGroup_counts`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/DifferenceOrbits.affineGroup_counts_of_free`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/DifferenceOrbits.invariant_iff_difference`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/DifferenceOrbits.mem_closure_recentred`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/DifferenceOrbits.mem_orbit_pair_iff`
