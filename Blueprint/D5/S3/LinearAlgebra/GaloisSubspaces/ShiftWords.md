# Words, the Shift and the Frobenius Map

## Abstract

Injective maps from words of digits into a finite field that turn the step w to w plus its shift into the Frobenius map exist exactly up to a length given by the degree of the field.

The binary Gray code replaces a number $x$ by the bitwise sum of $x$ and its half. On the binary digits this is the step $w \mapsto w + Sw$, where $S$ shifts every digit one position down. In a field with $q$ elements inside a larger field there is another natural step, the map $z \mapsto z^{q}$. Can the digits be placed in the field so that one step becomes the other?

A word of length $k$ over a ring $R$ is a function $w$ from the positions $0 \leq i < k$ to $R$. The set of these words is $R^{k}$. The word $e_{i}$ has the digit $1$ at position $i$ and zeros elsewhere. An exponent on a map counts iterations. Here $\lvert K \rvert$ is the number of elements of $K$, and $[L : K]$ is the dimension of $L$ over $K$. The number $n_{p}$ is the largest power of $p$ that divides $n$.

**Definition 1.1 (The shift on words).**

$$\begin{aligned}&\forall R\text{ semiring} , \;\forall k \in \mathbb{N}, \;\forall w \in R^{k}, \;\forall i < k,\\&\quad (i + 1 < k \Rightarrow (S_{k}w)_{i} = w_{i + 1}) \land (i + 1 = k \Rightarrow (S_{k}w)_{i} = 0)\end{aligned}$$

*Formalization.* `D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.shift` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The map $S_{k}$ is linear, and $S_{k}^{j}w = 0$ says that the digits of $w$ at the positions $i \geq j$ are zero.

**Theorem 1.2 (Periods of the step).**

$$\begin{aligned}&\forall p\text{ prime} , \;\forall R\text{ commutative ring of characteristic} \;p, \;\forall V\text{ module over} \;R,\\&\quad \forall S \in \operatorname{End}_{R}(V), \;\forall T : V \to V, \;\forall w \in V, \;(\forall v \in V, \;T(v) = v + S(v)) \Rightarrow\\&\quad \quad (\forall i \in \mathbb{N}, \;(T^{p^{i}}(w) = w \Leftrightarrow S^{p^{i}}(w) = 0))\\&\quad \quad \land \;(\forall t \in \mathbb{N}, \;S^{t}(w) \neq 0 \land S^{t + 1}(w) = 0 \Rightarrow \operatorname{per}_{T}(w) = \operatorname{min}\{ p^{i} \mid i \in \mathbb{N}, \;t + 1 \leq p^{i} \})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.periods_add_end` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The number $\operatorname{per}_{T}(w)$ is the least $s \geq 1$ with $T^{s}(w) = w$. In characteristic $p$ the binomial formula gives $(1 + S)^{p^{i}} = 1 + S^{p^{i}}$, which is the first statement. If $S^{t + 1}(w) = 0$, then $T^{p^{i}}$ fixes $w$ as soon as $p^{i}$ exceeds $t$, so the period is a power of $p$, and it is the first one that suffices.

For the binary words of the numbers $8$, $12$, $10$ and $15$ the Gray code runs through $8 \mapsto 12 \mapsto 10 \mapsto 15 \mapsto 8$. The word of $8$ is $e_{3}$, for which $t = 3$, and the period is $4$. The number $4$ has $t = 2$, and its period is also $4$.

**Theorem 1.3 (Linear maps that carry the shift to a given map).**

$$\begin{aligned}&\forall R\text{ field} , \;\forall V\text{ vector space over} \;R, \;\forall k \in \mathbb{N}, \;\forall A \in \operatorname{End}_{R}(V), \;\forall \varphi : R^{k} \to V\text{ linear} ,\\&\quad (\varphi\text{ injective}  \land \;\forall w \in R^{k}, \;\varphi(S_{k}w) = A(\varphi(w))) \Leftrightarrow\\&\quad \quad (0 < k \Rightarrow \varphi(e_{0}) \neq 0 \land A(\varphi(e_{0})) = 0) \land \forall i, \;1 \leq i < k \Rightarrow A(\varphi(e_{i})) = \varphi(e_{i - 1})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.shift_intertwiner` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Such a map is the same as a chain of vectors $\varphi(e_{0}), \varphi(e_{1})$ and so on, in which $A$ sends every vector to the preceding one and the first one to zero. If the first vector is not zero, the vectors are independent. A nonzero word in the kernel could be shifted until only its digit at position $0$ is not zero, and this would give $\varphi(e_{0}) = 0$.

**Theorem 1.4 (Lengths for which the digits fit into the field).**

$$\begin{aligned}&\forall p\text{ prime} , \;\forall K\text{ finite field of characteristic} \;p, \;\forall L/K\text{ finite} , \;\forall k \in \mathbb{N},\\&\quad ((\exists \psi : K^{k} \to L\text{ injective} , \;\forall w \in K^{k}, \;\psi(w + S_{k}w) = \psi(w)^{\lvert K \rvert }) \Leftrightarrow k \leq [L : K]_{p})\\&\quad \land \;((\exists \psi : K^{k} \to L\text{ linear injective} , \;\forall w \in K^{k}, \;\psi(w + S_{k}w) = \psi(w)^{\lvert K \rvert }) \Leftrightarrow k \leq [L : K]_{p})\\&\quad \land \;((\exists \psi : K^{k} \to L\text{ bijective} , \;\forall w \in K^{k}, \;\psi(w + S_{k}w) = \psi(w)^{\lvert K \rvert }) \Leftrightarrow k = [L : K] \land \exists a \in \mathbb{N}, \;k = p^{a})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.exists_injective_equivariant_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Arbitrary maps do not reach further than linear ones. The field with $2^{20}$ elements has a million elements, but it takes only binary words of length four, because $4$ is the largest power of two that divides $20$.

Suppose that $\psi$ exists and $k \geq 1$. By `D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.periods_add_end` the word $e_{k - 1}$ has a period $s$ that is a power of $p$ with $s \geq k$. Since $\psi$ is injective, its value has the same period under $z \mapsto z^{q}$, where $q = \lvert K \rvert$. All these periods divide $[L : K]$. So $s$ divides $[L : K]$, and $k \leq s \leq [L : K]_{p}$.

Conversely let $\nu = [L : K]_{p}$ and $N(z) = z^{q} - z$. By `D5/S3/LinearAlgebra/GaloisSubspaces/FrobeniusLattice.zeros_iterate_pow_sub_self` some $\theta$ satisfies $N^{\nu}(\theta) = 0$ and $N^{\nu - 1}(\theta) \neq 0$. The vectors $N^{\nu - 1 - i}(\theta)$ with $0 \leq i < k$ form a chain as in `D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.shift_intertwiner`. A bijection exists only if $K^{k}$ and $L$ have equally many elements, that is $k = [L : K]$. Then $k \leq [L : K]_{p}$ forces $k$ to be a power of $p$.

**Theorem 1.5 (Images of the layers under linear maps).**

$$\begin{aligned}&\forall K\text{ finite field} , \;\forall L/K\text{ finite} , \;\forall k \in \mathbb{N}, \;\forall \psi : K^{k} \to L\text{ linear injective} ,\\&\quad (\forall w \in K^{k}, \;\psi(w + S_{k}w) = \psi(w)^{\lvert K \rvert }) \Rightarrow\\&\quad \quad \forall j \in \mathbb{N}, \;\psi(\{ w \in K^{k} \mid S_{k}^{j}w = 0 \}) = \{ z \in L \mid N_{L/K}^{\operatorname{min}(j, k)}(z) = 0 \}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.linear_equivariant_image` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shuhong Gao and Todd Mateer (2010). *Additive Fast Fourier Transforms over Finite Fields*. DOI: [10.1109/TIT.2010.2079016](https://doi.org/10.1109/TIT.2010.2079016).

*Commentary.*

The map $N_{L/K}(z) = z^{\lvert K \rvert } - z$ is `D5/S3/LinearAlgebra/GaloisSubspaces/FrobeniusLattice.powSubSelf`, and an exponent on it counts iterations. The words with $S_{k}^{j}w = 0$ use only the first $j$ digits. So the subspace spanned by the first $j$ values $\psi(e_{i})$ is the same for all maps $\psi$ and is given by an equation. The left side is contained in the right side because $\psi \circ S_{k} = N_{L/K} \circ \psi$, and both sides have $\lvert K \rvert ^{\operatorname{min}(j, k)}$ elements.

**Theorem 1.6 (Layers preserved by every map).**

$$\begin{aligned}&\forall p\text{ prime} , \;\forall R\text{ commutative ring of characteristic} \;p, \;\forall M\text{ monoid} , \;\forall q, k \in \mathbb{N}, \;\forall \psi : R^{k} \to M\text{ injective} ,\\&\quad (\forall w \in R^{k}, \;\psi(w + S_{k}w) = \psi(w)^{q}) \Rightarrow\\&\quad \quad \forall j \in \mathbb{N}, \;\psi(\{ w \in R^{k} \mid S_{k}^{p^{j}}w = 0 \}) = \{ z \in \psi(R^{k}) \mid z^{q^{p^{j}}} = z \}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.equivariant_image_pow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

No linearity is assumed here, and the target needs only a multiplication. The equation $S_{k}^{p^{j}}w = 0$ says that the step returns to $w$ after $p^{j}$ repetitions, by `D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.periods_add_end`, and this property is visible in the image.

Which layers have this property for all bijections onto a field is answered in `D5/S3/LinearAlgebra/GaloisSubspaces/LayerRigidity.layer_preserved_iff`.

## References

- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/FrobeniusLattice.powSubSelf`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/FrobeniusLattice.zeros_iterate_pow_sub_self`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/LayerRigidity.layer_preserved_iff`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.equivariant_image_pow`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.exists_injective_equivariant_iff`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.linear_equivariant_image`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.periods_add_end`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.periods_add_end`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.shift`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.shift_intertwiner`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.shift_intertwiner`
- Dependency: [D5/S3/LinearAlgebra/GaloisSubspaces/FrobeniusLattice](FrobeniusLattice.md)
