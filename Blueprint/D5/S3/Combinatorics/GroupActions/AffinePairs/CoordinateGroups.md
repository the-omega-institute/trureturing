# Affine Groups with Diagonal and Monomial Linear Part

## Abstract

For affine maps that scale every coordinate separately, the orbit of a pair of points is given by the set of coordinates where the two points agree. If the coordinates may also be permuted, only the Hamming distance remains.

The words of length $n$ over a set $K$ are written as functions $x : \iota \to K$, where $\iota$ is a set of $n$ coordinates. Let $K$ be a field. Three groups of affine maps on $K^{\iota}$ are natural. In the smallest one the linear part multiplies all coordinates by one scalar. In the second one every coordinate has its own scalar. In the third one the coordinates may also be permuted. How many orbits do these groups have on the pairs of points, and what does the orbit of a pair remember?

The affine group with linear part $H$ is $\operatorname{Aff}(H, V)$, the group of the maps $w \mapsto hw + t$ from `D5/S3/Combinatorics/GroupActions/AffinePairs/DifferenceOrbits.affineGroup`. The group of nonzero elements of $K$ is $K^{*}$. The Hamming distance $\operatorname{dist}(x, y)$ is the number of coordinates $i$ with $x_{i} \neq y_{i}$. If a group $G$ acts on a set $X$, then $\operatorname{orbit}(G, x)$ is the orbit of $x$ and $\operatorname{orbits}(G, X)$ is the set of all orbits. Finally $\lvert X \rvert$ is the number of elements of $X$, read as $0$ if $X$ is infinite.

The group of scalars is covered by `D5/S3/Combinatorics/GroupActions/AffinePairs/DifferenceOrbits.affineGroup_counts_of_free`. If $K$ has $q$ elements and $n \geq 1$, it has $1 + (q^{n} - 1)/(q - 1)$ orbits.

**Theorem 1.1 (One scalar for every coordinate).**

$$\begin{aligned}&\forall(K, \iota : \operatorname{Type})\;[\operatorname{DivisionRing}(K)]\;[\operatorname{Fintype}(\iota)], \;\operatorname{with}\;G = \operatorname{Aff}((K^{*})^{\iota}, K^{\iota}), \;q = \lvert K \rvert , \;n = \lvert \iota \rvert ,\\&\quad (\forall x, y \in K^{\iota}, \;\operatorname{orbit}(G, (x, y)) = \{ (x', y') \mid \forall i \in \iota, \;(x'_{i} = y'_{i} \Leftrightarrow x_{i} = y_{i}) \})\\&\quad \land \;(\forall x, y \in K^{\iota}, \;\lvert \operatorname{orbit}(G, (x, y)) \rvert = q^{n} \cdot (q - 1)^{\operatorname{dist}(x, y)})\\&\quad \land \;\lvert \operatorname{orbits}(G, K^{\iota} \times K^{\iota}) \rvert = 2^{n}\\&\quad \land \;\lvert G \rvert = (q - 1)^{n} \cdot q^{n}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupActions/AffinePairs/CoordinateGroups.diagonal_pairs` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The orbit remembers the set of coordinates where the two points agree, and nothing else. The number of orbits does not depend on $K$. If $K$ is infinite, $q = 0$ and $q - 1$ is read as $0$.

By `D5/S3/Combinatorics/GroupActions/AffinePairs/DifferenceOrbits.mem_orbit_pair_iff` only the difference $d = x - y$ matters. Two vectors lie in one orbit of $(K^{*})^{\iota}$ exactly if they have the same zero coordinates.

**Definition 1.2 (The monomial group).**

$$\begin{aligned}&\forall(K, \iota : \operatorname{Type})\;[\operatorname{Field}(K)],\\&\quad \operatorname{Mon}(K, \iota) = \{ g \in \operatorname{GL}(K^{\iota}) \mid \exists u \in (K^{*})^{\iota}, \;\exists \sigma \in \operatorname{Perm}(\iota), \;\forall w \in K^{\iota}, \;\forall i \in \iota, \;g(w)_{i} = u_{i}w_{\sigma(i)} \}\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/GroupActions/AffinePairs/CoordinateGroups.monomialGroup` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

If the coordinates are numbered from $1$ to $n$, these are the maps given by matrices with exactly one nonzero entry in every row and in every column.

**Theorem 1.3 (Scalars and permutations of the coordinates).**

$$\begin{aligned}&\forall(K, \iota : \operatorname{Type})\;[\operatorname{Field}(K)]\;[\operatorname{Fintype}(\iota)], \;\operatorname{with}\;G = \operatorname{Aff}(\operatorname{Mon}(K, \iota), K^{\iota}), \;q = \lvert K \rvert , \;n = \lvert \iota \rvert ,\\&\quad (\forall x, y \in K^{\iota}, \;\operatorname{orbit}(G, (x, y)) = \{ (x', y') \mid \operatorname{dist}(x', y') = \operatorname{dist}(x, y) \})\\&\quad \land \;(\forall x, y \in K^{\iota}, \;\lvert \operatorname{orbit}(G, (x, y)) \rvert = q^{n} \cdot (\operatorname{binom}(n, \operatorname{dist}(x, y)) \cdot (q - 1)^{\operatorname{dist}(x, y)}))\\&\quad \land \;\lvert \operatorname{orbits}(G, K^{\iota} \times K^{\iota}) \rvert = n + 1\\&\quad \land \;\lvert G \rvert = (q - 1)^{n} \cdot n! \cdot q^{n}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupActions/AffinePairs/CoordinateGroups.monomial_pairs` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edwin R. van Dam, Jack H. Koolen, Hajime Tanaka (2016). *Distance-regular graphs*. DOI: [10.37236/4925](https://doi.org/10.37236/4925). URL: <https://arxiv.org/abs/1410.6294v2>.

*Commentary.*

The Hamming graph has the words as vertices, and two words are joined if they differ in one coordinate. By the first line its automorphisms permute the pairs at every fixed distance transitively. This property of the Hamming graphs is well known under the name distance-transitive. The theorem adds that affine maps with monomial linear part suffice if the alphabet is a field. It also gives the sizes.

A difference $d$ can be moved by a permutation and by scalars to every vector with the same number of nonzero coordinates. There are $\operatorname{binom}(n, m) \cdot (q - 1)^{m}$ vectors with $m$ nonzero coordinates.

**Theorem 1.4 (The homotheties of one ratio).**

$$\begin{aligned}&\forall(K, \iota : \operatorname{Type})\;[\operatorname{DivisionRing}(K)](c \in K^{*}), \;c \neq 1 \Rightarrow\\&\quad \operatorname{closure}(\{ w \mapsto c(w - a) + a \mid a \in K^{\iota} \}) = \operatorname{Aff}(\operatorname{powers}(c), K^{\iota})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupActions/AffinePairs/CoordinateGroups.closure_homotheties` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The map $w \mapsto c(w - a) + a$ is the homothety with ratio $c$ and centre $a$. The group $\operatorname{powers}(c)$ contains all powers of $c$ with integer exponents. Neither $K$ nor the number of coordinates has to be finite. For $c = 1$ every homothety is the identity, so the condition $c \neq 1$ is needed if there is a coordinate.

Every vector $t$ has the form $- (ca) + a$ with $a = (1 - c)^{ - 1}t$. So the group contains all translations, by `D5/S3/Combinatorics/GroupActions/AffinePairs/DifferenceOrbits.mem_closure_recentred`. If the powers of $c$ are all nonzero scalars, the homotheties generate $\operatorname{Aff}(K^{*}, K^{\iota})$, the smallest of the three groups above.

**Theorem 1.5 (Generators of the larger groups).**

$$\begin{aligned}&\forall(K, \iota : \operatorname{Type})\;[\operatorname{Field}(K)]\;[\operatorname{Finite}(\iota)](c \in K^{*}), \;c \neq 1 \Rightarrow \operatorname{powers}(c) = K^{*} \Rightarrow\\&\quad \operatorname{closure}(A \cup B) = \operatorname{Aff}((K^{*})^{\iota}, K^{\iota})\\&\quad \land \;\operatorname{closure}(A \cup (B \cup P)) = \operatorname{Aff}(\operatorname{Mon}(K, \iota), K^{\iota})\\&\quad \operatorname{where}\;A = \{ w \mapsto c(w - a) + a \mid a \in K^{\iota} \}, \;B = \{ w \mapsto \operatorname{update}(w, i, cw_{i}) \mid i \in \iota \}, \;P = \{ w \mapsto w \circ \sigma \mid \sigma \in \operatorname{Perm}(\iota) \}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupActions/AffinePairs/CoordinateGroups.closure_homotheties_coordinates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The set $A$ consists of the homotheties with ratio $c$. A map in $B$ multiplies the coordinate $i$ by $c$ and fixes the other coordinates. A map in $P$ permutes the coordinates.

Every finite field with more than two elements contains such a scalar $c$, and no infinite field does. Both conditions on $c$ are needed if there is a coordinate.

## References

- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/CoordinateGroups.closure_homotheties`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/CoordinateGroups.closure_homotheties_coordinates`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/CoordinateGroups.diagonal_pairs`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/CoordinateGroups.monomialGroup`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/CoordinateGroups.monomial_pairs`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/DifferenceOrbits.affineGroup`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/DifferenceOrbits.affineGroup_counts_of_free`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/DifferenceOrbits.mem_closure_recentred`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/DifferenceOrbits.mem_orbit_pair_iff`
- Dependency: [D5/S3/Combinatorics/GroupActions/AffinePairs/DifferenceOrbits](DifferenceOrbits.md)
