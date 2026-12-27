# Layers Shared by All Equivariant Bijections

## Abstract

Among the layers of words given by the vanishing of a power of the shift, exactly those whose index is a power of the characteristic or at least the length of the words have the same image under all bijections onto the field that turn the step into the Frobenius map.

Let $K$ be a finite field of characteristic $p$, and let $L/K$ be an extension whose degree $n$ is a power of $p$. Then the words of length $n$ over $K$ can be matched with the elements of $L$ so that the step $w \mapsto w + S_{n}w$ becomes the map $z \mapsto z^{\lvert K \rvert }$. All linear matchings send the words that use only the first $k$ digits to the same subspace. Which of these statements survive when the matching is not linear?

A word of length $k$ over a ring $R$ is a function $w$ from the positions $0 \leq i < k$ to $R$. The set of these words is $R^{k}$. The word $e_{i}$ has the digit $1$ at position $i$ and zeros elsewhere. The shift $S_{k}$ is `D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.shift`. It moves every digit one position down and writes $0$ at the top. The map $N_{L/K}(z) = z^{\lvert K \rvert } - z$ is `D5/S3/LinearAlgebra/GaloisSubspaces/FrobeniusLattice.powSubSelf`, and an exponent on it counts iterations. The layer with index $k$ is the set of the words of length $n$ with $S_{n}^{k}w = 0$, whose digits vanish from position $k$ on.

**Theorem 1.1 (Which layers are preserved by every bijection).**

$$\begin{aligned}&\forall p\text{ prime} , \;\forall K\text{ finite field of characteristic} \;p, \;\forall L/K\text{ finite} , \;\forall n, a, k \in \mathbb{N}, \;n = [L : K] \land n = p^{a} \Rightarrow\\&\quad ((\forall \varphi : K^{n} \to L\text{ bijective} , \;(\forall w \in K^{n}, \;\varphi(w + S_{n}w) = \varphi(w)^{\lvert K \rvert }) \Rightarrow\\&\quad \quad \quad \varphi(\{ w \in K^{n} \mid S_{n}^{k}w = 0 \}) = \{ z \in L \mid N_{L/K}^{k}(z) = 0 \})\\&\quad \quad \Leftrightarrow (\exists j \in \mathbb{N}, \;k = p^{j}) \lor n \leq k)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/GaloisSubspaces/LayerRigidity.layer_preserved_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For $k = p^{j}$ the statement follows from `D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.equivariant_image_pow`, because the zeros of $N_{L/K}^{p^{j}}$ are the solutions of $z^{q^{p^{j}}} = z$ with $q = \lvert K \rvert$. For $k \geq n$ the layer contains all words, and all elements of $L$ are zeros of $N_{L/K}^{k}$.

For the converse let $k < n$, and let $\varphi$ be such a bijection. Taking inverses, with $0$ sent to $0$, commutes with the $q$-th power. So the map $w \mapsto \varphi(w)^{ - 1}$ is another bijection of the same kind. If both map the layer with index $k$ onto the set $V$ of the zeros of $N_{L/K}^{k}$, then $V$ contains the inverses of its nonzero elements. The map $N_{L/K}$ is linear over $K$, so $V$ is a $K$-subspace. The identity of Hua, $a^{2}b = a - (a^{ - 1} + (b^{ - 1} - a)^{ - 1})^{ - 1}$ for nonzero $a$ and $b$ with $ab \neq 1$, shows that $V$ contains $a^{2}b$ along with $a$ and $b$.

For $k \geq 1$ the space $V$ contains $1$, and with it the squares of its elements. If $p$ is odd, the squares of $a$, $b$ and $a + b$ give the product. If $p = 2$, note that the $q$-th power commutes with $N_{L/K}$ and is therefore a bijection of the finite set $V$. So every element of $V$ is the square of an element of $V$. In both cases $V$ is closed under products and is a field. By `D5/S3/LinearAlgebra/GaloisSubspaces/CyclicExtensions.ker_sub_one_pow_isField_iff` the index $k$ is a power of $p$. For $k = 0$ the layer is the zero word alone, and a bijection may send it to a nonzero element of $K$.

For $\lvert K \rvert = 2$ and $n = 4$ the layers with $2$, $4$ and $16$ words are preserved by all bijections. The layer with $8$ words is sent to the elements of trace zero by linear bijections, but not by all bijections.

## References

- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/CyclicExtensions.ker_sub_one_pow_isField_iff`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/FrobeniusLattice.powSubSelf`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/LayerRigidity.layer_preserved_iff`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.equivariant_image_pow`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.shift`
- Dependency: [D5/S3/LinearAlgebra/GaloisSubspaces/CyclicExtensions](CyclicExtensions.md)
- Dependency: [D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords](ShiftWords.md)
