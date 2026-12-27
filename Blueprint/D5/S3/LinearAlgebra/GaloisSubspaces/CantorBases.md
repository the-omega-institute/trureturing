# Cantor Bases

## Abstract

The linear bijections from words onto a finite field that turn the step w to w plus its shift into the Frobenius map are given by the Cantor bases, and their number is computed.

In the field with $16$ elements let $\zeta$ be a root of $X^{4} + X + 1$. The four elements $1$, $\zeta^{2} + \zeta + 1$, $\zeta^{2}$ and $\zeta^{3}$ have a special property. If $z$ is one of the last three, then $z^{2} + z$ is the element before it. So squaring adds to each basis element its predecessor. On coordinates this is the Gray code, which adds to each binary digit the next higher one. Bases of this kind were introduced by Cantor for fast arithmetic. This section treats them over an arbitrary finite field $K$.

A word of length $k$ over a ring $R$ is a function $w$ from the positions $0 \leq i < k$ to $R$. The set of these words is $R^{k}$. The word $e_{i}$ has the digit $1$ at position $i$ and zeros elsewhere. The shift $S_{k}$ is `D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.shift`. It moves every digit one position down and writes $0$ at the top. The map $N_{L/K}(z) = z^{\lvert K \rvert } - z$ is `D5/S3/LinearAlgebra/GaloisSubspaces/FrobeniusLattice.powSubSelf`, and an exponent on it counts iterations. The trace is written $\operatorname{Tr}_{L/K}$, and $[L : K]$ is the dimension of $L$ over $K$.

**Theorem 1.1 (Three descriptions of a Cantor basis).**

$$\begin{aligned}&\forall p\text{ prime} , \;\forall K\text{ finite field of characteristic} \;p, \;\forall L/K\text{ finite} , \;\forall n \in \mathbb{N}, \;n = [L : K] \Rightarrow \forall \varphi : K^{n} \to L\text{ linear} ,\\&\quad \text{ the following three statements are equivalent}  :\\&\quad \quad (1)\;\varphi\text{ bijective}  \land \;\forall w \in K^{n}, \;\varphi(w + S_{n}w) = \varphi(w)^{\lvert K \rvert }\\&\quad \quad (2)\;\varphi(e_{0}) \neq 0 \land \varphi(e_{0})^{\lvert K \rvert } = \varphi(e_{0}) \land \forall i, \;1 \leq i < n \Rightarrow \varphi(e_{i})^{\lvert K \rvert } - \varphi(e_{i}) = \varphi(e_{i - 1})\\&\quad \quad (3)\;(\exists a \in \mathbb{N}, \;n = p^{a}) \land \exists \theta \in L, \;\operatorname{Tr}_{L/K}(\theta) \neq 0 \land \forall i < n, \;\varphi(e_{i}) = N_{L/K}^{n - 1 - i}(\theta)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/GaloisSubspaces/CantorBases.cantor_basis_tfae` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shuhong Gao and Todd Mateer (2010). *Additive Fast Fourier Transforms over Finite Fields*. DOI: [10.1109/TIT.2010.2079016](https://doi.org/10.1109/TIT.2010.2079016).

*Commentary.*

Statement (2) is the recursive definition of the basis. Its first two conditions say that $\varphi(e_{0})$ is a nonzero element of $K$. That the elements $\varphi(e_{i})$ form a basis need not be assumed. Statement (3) gives all solutions of the recursion. It includes the fact that a solution exists only when the degree is a power of the characteristic.

The equivalence of (1) and (2) is `D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.shift_intertwiner` for the map $A = N_{L/K}$. Given (1), the degree is a power of $p$ by `D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.exists_injective_equivariant_iff`. The recursion determines all $\varphi(e_{i})$ from $\theta = \varphi(e_{n - 1})$, and $\varphi(e_{0}) = N_{L/K}^{n - 1}(\theta)$ is the trace of $\theta$ by `D5/S3/LinearAlgebra/GaloisSubspaces/FrobeniusLattice.zeros_iterate_pow_sub_self`. The same formulas lead from (3) to (2).

For $K$ with two elements the condition on $\varphi(e_{0})$ leaves only $\varphi(e_{0}) = 1$. In this case the construction from an element of trace one is described by Gao and Mateer, who attribute the basis to Cantor.

**Theorem 1.2 (Number of Cantor bases).**

$$\begin{aligned}&\forall p\text{ prime} , \;\forall K\text{ finite field of characteristic} \;p, \;\forall L/K\text{ finite} , \;\forall n, q \in \mathbb{N}, \;n = [L : K] \land q = \lvert K \rvert \land (\exists a \in \mathbb{N}, \;n = p^{a}) \Rightarrow\\&\quad \quad \lvert \{ \varphi : K^{n} \to L \mid \varphi\text{ linear bijective}  \land \;\forall w \in K^{n}, \;\varphi(w + S_{n}w) = \varphi(w)^{q} \} \rvert = q^{n} - q^{n - 1}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/GaloisSubspaces/CantorBases.card_linear_equivariant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trevor Hyde (2018). *Normal elements in finite fields*. URL: <https://arxiv.org/abs/1809.02155>.

*Commentary.*

By the previous theorem the bijections correspond to the elements $\theta$ of nonzero trace. The elements of trace zero are the zeros of $N_{L/K}^{n - 1}$, and there are $q^{n - 1}$ of them by `D5/S3/LinearAlgebra/GaloisSubspaces/FrobeniusLattice.zeros_iterate_pow_sub_self`. If the degree is not a power of $p$, then there is no such bijection, by `D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.exists_injective_equivariant_iff`.

The field with $16$ elements has $16 - 8 = 8$ Cantor bases over the field with two elements. If the degree is a power of $p$, the number $q^{n} - q^{n - 1}$ is also the number of elements whose conjugates form a basis of $L$. The general formula for that number has a factor for every divisor of the part of the degree that is prime to $p$, and here $1$ is the only such divisor.

## References

- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/CantorBases.cantor_basis_tfae`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/CantorBases.card_linear_equivariant`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/FrobeniusLattice.powSubSelf`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/FrobeniusLattice.zeros_iterate_pow_sub_self`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.exists_injective_equivariant_iff`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.shift`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.shift_intertwiner`
- Dependency: [D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords](ShiftWords.md)
