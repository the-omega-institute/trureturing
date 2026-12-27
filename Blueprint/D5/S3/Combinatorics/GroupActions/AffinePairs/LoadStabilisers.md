# Maps That Preserve the Load

## Abstract

Among the invertible affine maps over the field with four elements, only the permutations of the coordinates preserve the load of every pair. The pairs with the smallest and the largest load in the orbit of the constant differences are determined.

The field with four elements is $\mathbb{F}_{4} = \{ 0, 1, \omega, \omega + 1 \}$ with $\omega^{2} = \omega + 1$. The words of length $n$ over a set $K$ are written as functions $x : \iota \to K$, where $\iota$ is a set of $n$ coordinates. The load of a pair of words is $\operatorname{load}(x, y) = \sum_{i}\operatorname{digitLoad}(x_{i}, y_{i})$. It is defined in `D5/S3/Combinatorics/GroupActions/AffinePairs/DigitLoad.load`.

The group $\operatorname{Aff}(H, V)$ consists of the maps $w \mapsto hw + t$ with $h \in H$ and $t \in V$. Two choices of $H$ occur here. The group $\mathbb{F}_{4}^{*} = \{ 1, \omega, \omega + 1 \}$ acts by scalar multiplication, and $\operatorname{GL}(\mathbb{F}_{4}^{\iota})$ is the group of all invertible linear maps from $\mathbb{F}_{4}^{\iota}$ to itself. Which of the affine maps leave the load of all pairs unchanged? Which pairs have the extreme loads $0$ and $3n$?

**Theorem 1.1 (Maps that preserve the load of every pair).**

$$\begin{aligned}&\forall(\iota : \operatorname{Type})\;[\operatorname{Fintype}(\iota)](g \in \operatorname{Aff}(\operatorname{GL}(\mathbb{F}_{4}^{\iota}), \mathbb{F}_{4}^{\iota})),\\&\quad (\forall x, y \in \mathbb{F}_{4}^{\iota}, \;\operatorname{load}(g(x), g(y)) = \operatorname{load}(x, y)) \Leftrightarrow \exists \sigma \in \operatorname{Perm}(\iota), \;\forall w \in \mathbb{F}_{4}^{\iota}, \;g(w) = w \circ \sigma\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupActions/AffinePairs/LoadStabilisers.load_invariant_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A permutation of the coordinates only reorders the terms of the load. No other invertible affine map preserves it. In particular the load is not invariant under translations or under multiplication by $\omega$ if there is at least one coordinate.

The pair of zero words has load $0$. A map $w \mapsto hw + t$ that preserves the load sends it to a pair $(t, t)$ with load $0$, so $t = 0$. The loads of $(0, v)$ and $(0, \omega v)$ add up to $2$ exactly if one digit of $v$ is $1$ and all others are $0$. So $h$ permutes these words, and a linear map is determined by their images.

It is not enough that $h$ is additive. The map that exchanges the two bits $a$ and $b$ of every digit $a + b\omega$ is additive and preserves the load of every pair. It is not linear over $\mathbb{F}_{4}$ if there is a coordinate.

**Theorem 1.2 (Maps that preserve one coordinate of every digit).**

$$\begin{aligned}&\forall(\iota : \operatorname{Type}), \;\operatorname{with}\;G = \operatorname{Aff}(\operatorname{GL}(\mathbb{F}_{4}^{\iota}), \mathbb{F}_{4}^{\iota}),\\&\quad (\forall g \in G, \;(\forall w \in \mathbb{F}_{4}^{\iota}, \;\forall i \in \iota, \;\operatorname{im}(g(w)_{i}) = \operatorname{im}(w_{i})) \Leftrightarrow\\&\quad \quad \exists t \in \{ 0, 1 \}^{\iota}, \;\forall w \in \mathbb{F}_{4}^{\iota}, \;g(w) = w + t)\\&\quad \land \;([\operatorname{Finite}(\iota)] \Rightarrow \lvert \{ g \in G \mid \forall w \in \mathbb{F}_{4}^{\iota}, \;\forall i \in \iota, \;\operatorname{im}(g(w)_{i}) = \operatorname{im}(w_{i}) \} \rvert = 2^{\lvert \iota  \rvert })\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupActions/AffinePairs/LoadStabilisers.im_invariant_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here $\operatorname{im}(a + b\omega) = b$ for $a, b \in \{ 0, 1 \}$. A map of $G$ that keeps this bit of every digit is a translation that can change only the other bit.

A digit $d$ is determined by $\operatorname{im}(d)$ and $\operatorname{im}(\omega d)$, and a linear map commutes with the multiplication by $\omega$. This fixes the linear part. Again additivity is not enough. The map that sends every digit $a + b\omega$ to $(a + b) + b\omega$ is additive and keeps the bit $b$. It is not a translation if there is a coordinate.

**Theorem 1.3 (The pairs with the smallest and the largest load).**

$$\begin{aligned}&\forall(\iota : \operatorname{Type})\;[\operatorname{Fintype}(\iota)](x, y \in \mathbb{F}_{4}^{\iota})(u \in \mathbb{F}_{4}^{*}), \;(\forall i \in \iota, \;x_{i} - y_{i} = u) \Rightarrow\\&\quad \operatorname{with}\;O = \operatorname{orbit}(\operatorname{Aff}(\mathbb{F}_{4}^{*}, \mathbb{F}_{4}^{\iota}), (x, y)),\\&\quad \quad \{ p \in O \mid \operatorname{load}(p) = 0 \} = \{ (\mathbf{\omega + 1}, \mathbf{0}) \}\\&\quad \quad \land \;\{ p \in O \mid \operatorname{load}(p) = 3 \cdot \lvert \iota \rvert \} = \{ (\mathbf{1}, \mathbf{\omega + 1}), (\mathbf{\omega}, \mathbf{\omega + 1}) \}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupActions/AffinePairs/LoadStabilisers.constant_difference_extremes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A bold digit stands for the word with all digits equal to it. The orbit $O$ is the same for all $x$, $y$ and $u$, by `D5/S3/Combinatorics/GroupActions/AffinePairs/DifferenceOrbits.mem_orbit_pair_iff`. By `D5/S3/Combinatorics/GroupActions/AffinePairs/OrbitLoads.scalar_orbit_full_range` it is the only orbit of this group that contains both extreme loads.

The load of a pair is $0$ only if all digits of $x$ are $0$ or $\omega + 1$ and all digits of $y$ are $0$. It is $3n$ only if all digits of $x$ are $1$ or $\omega$ and all digits of $y$ are $\omega + 1$. For a constant nonzero difference this leaves the pairs in the statement.

## References

- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/DifferenceOrbits.mem_orbit_pair_iff`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/DigitLoad.load`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/LoadStabilisers.constant_difference_extremes`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/LoadStabilisers.im_invariant_iff`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/LoadStabilisers.load_invariant_iff`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/OrbitLoads.scalar_orbit_full_range`
- Dependency: [D5/S3/Combinatorics/GroupActions/AffinePairs/DigitLoad](DigitLoad.md)
