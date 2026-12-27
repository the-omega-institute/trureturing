# The Frobenius Map of a Finite Field

## Abstract

For an extension of finite fields the subspaces stable under the Frobenius map are counted, their chains and flags are determined, and the zeros of the iterates of the q-th power map minus the identity are described.

Let $K$ be a finite field with $q$ elements and let $L/K$ be a finite extension. The map $z \mapsto z^{q}$ is an automorphism of $L$ that fixes $K$, and its powers are all such automorphisms. So the results on cyclic Galois extensions apply, and all numbers that occur in them can be computed from $q$ and the degree.

Here $[L : K]$ is the dimension of $L$ over $K$, $\operatorname{Sub}_{K}(L)$ is the set of $K$-linear subspaces of $L$, and $n_{p}$ is the largest power of $p$ that divides $n$. For $d$ prime to $q$ the order of $q$ modulo $d$, written $\operatorname{ord}_{d}(q)$, is the least $s \geq 1$ with $d \mid q^{s} - 1$. The number of residues modulo $d$ that are prime to $d$ is $\phi(d)$. A set of subspaces is a chain when any two of its members are comparable by inclusion.

**Definition 1.1 (The q-th power map minus the identity).**

$$\begin{aligned}&\forall K\text{ finite field} , \;\forall L/K\text{ field extension} , \;\forall z \in L, \;N_{L/K}(z) = z^{\lvert K \rvert } - z\end{aligned}$$

*Formalization.* `D5/S3/LinearAlgebra/GaloisSubspaces/FrobeniusLattice.powSubSelf` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The map $N_{L/K}$ is linear over $K$, because $(x + y)^{q} = x^{q} + y^{q}$ in $L$ and $c^{q} = c$ for $c \in K$. Its iterates are written $N_{L/K}^{k}$, and $N_{L/K}^{0}$ is the identity.

**Theorem 1.2 (Subspaces stable under the Frobenius map).**

$$\begin{aligned}&\forall p\text{ prime} , \;\forall K\text{ finite field of characteristic} \;p, \;\forall L/K\text{ finite} , \;\forall q, n, \nu, m, r \in \mathbb{N}, \;\forall Y \subseteq \operatorname{Sub}_{K}(L),\\&\quad q = \lvert K \rvert \land n = [L : K] \land \nu = n_{p} \land n = \nu m \land r = \sum_{d \mid m}\phi(d)/\operatorname{ord}_{d}(q)\\&\quad \land \;Y = \{ V \in \operatorname{Sub}_{K}(L) \mid \forall x \in V, \;x^{q} \in V \} \Rightarrow\\&\quad \quad \lvert Y \rvert = (\nu + 1)^{r} \land \operatorname{max}\{ \lvert C \rvert \mid C \subseteq Y\text{ chain} \;\} = \nu r + 1\\&\quad \quad \land \;(Y\text{ is a chain}  \Leftrightarrow \exists a \in \mathbb{N}, \;n = p^{a})\\&\quad \quad \land \;((\exists V : \{ i \in \mathbb{N} \mid i \leq n \} \to Y, \;\forall i, \;\operatorname{dim}_{K}(V_{i}) = i \land \forall j \geq i, \;V_{i} \subseteq V_{j}) \Leftrightarrow m \mid q - 1)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/GaloisSubspaces/FrobeniusLattice.frobenius_stable_subspaces` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trevor Hyde (2018). *Normal elements in finite fields*. URL: <https://arxiv.org/abs/1809.02155>.

*Commentary.*

The four statements give the number of stable subspaces, the length of the longest chains, the case of a single chain and the case of a complete flag.

Over $K$ one has $X^{n} - 1 = (X^{m} - 1)^{\nu}$, and $X^{m} - 1$ is the product of the cyclotomic polynomials with index $d \mid m$. The polynomial with index $d$ splits into $\phi(d)/\operatorname{ord}_{d}(q)$ irreducible factors, all of degree $\operatorname{ord}_{d}(q)$. So $r$ is the number of irreducible factors, and `D5/S3/LinearAlgebra/GaloisSubspaces/InvariantChains.invariant_subspaces_count` gives the first two statements. The third is a case of `D5/S3/LinearAlgebra/GaloisSubspaces/StableChains.galois_stable_isChain_iff`. By `D5/S3/LinearAlgebra/GaloisSubspaces/InvariantChains.exists_invariant_flag_iff` a flag exists when all these degrees are one, which means that $m$ divides $q - 1$.

For $q = 2$ a complete flag exists only if $n$ is a power of two, and then the stable subspaces form a chain. For $q = 2$ and $n = 20$ one finds $\nu = 4$, $m = 5$ and $r = 1 + 4/4 = 2$, hence $25$ stable subspaces, longest chains with $9$ members and no flag. For $q = 3$ and $n = 6$ one finds $\nu = 3$, $m = 2$ and $r = 2$. There are $16$ stable subspaces, they do not form a chain, and there is a complete flag with $7$ members.

**Theorem 1.3 (Zeros of the iterates).**

$$\begin{aligned}&\forall p\text{ prime} , \;\forall K\text{ finite field of characteristic} \;p, \;\forall L/K\text{ finite} , \;\forall q, n \in \mathbb{N}, \;q = \lvert K \rvert \land n = [L : K] \Rightarrow\\&\quad \quad (\forall k \in \mathbb{N}, \;\lvert \{ z \in L \mid N_{L/K}^{k}(z) = 0 \} \rvert = q^{\operatorname{min}(k, n_{p})})\\&\quad \quad \land \;(\forall j \in \mathbb{N}, \;\forall z \in L, \;(N_{L/K}^{p^{j}}(z) = 0 \Leftrightarrow z^{q^{p^{j}}} = z))\\&\quad \quad \land \;((\exists a \in \mathbb{N}, \;n = p^{a}) \Leftrightarrow \forall z \in L, \;\operatorname{Tr}_{L/K}(z) = N_{L/K}^{n - 1}(z))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/GaloisSubspaces/FrobeniusLattice.zeros_iterate_pow_sub_self` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shuhong Gao and Todd Mateer (2010). *Additive Fast Fourier Transforms over Finite Fields*. DOI: [10.1109/TIT.2010.2079016](https://doi.org/10.1109/TIT.2010.2079016).

*Commentary.*

The map $N_{L/K}$ is `D5/S3/LinearAlgebra/GaloisSubspaces/FrobeniusLattice.powSubSelf`, and $\operatorname{Tr}_{L/K}$ is the trace. For $q = 2$ and $n = 4$ the first four iterates have $2$, $4$, $8$ and $16$ zeros in the field with $16$ elements. These are the field with two elements, the field with four elements, the elements of trace zero and the whole field. In the field with $64$ elements the numbers are $2$, $4$, $4$, $4$, because the largest power of two that divides $6$ is $2$.

The first two statements and the formula for the trace are `D5/S3/LinearAlgebra/GaloisSubspaces/CyclicExtensions.ker_sub_one_pow` and `D5/S3/LinearAlgebra/GaloisSubspaces/PrimePowerDegree.tower_eq_ker_and_trace` for the automorphism $\sigma(z) = z^{q}$, for which $\sigma - 1 = N_{L/K}$.

Conversely suppose that the iterate of order $n - 1$ is the trace. Its values lie in $K$, and $N_{L/K}$ vanishes on $K$. So the iterate of order $n$ is zero on all $q^{n}$ elements of $L$. By the first statement it has at most $q^{n_{p}}$ zeros. Hence $n \leq n_{p}$, and $n$ is a power of $p$.

## References

- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/CyclicExtensions.ker_sub_one_pow`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/FrobeniusLattice.frobenius_stable_subspaces`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/FrobeniusLattice.powSubSelf`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/FrobeniusLattice.powSubSelf`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/FrobeniusLattice.zeros_iterate_pow_sub_self`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/InvariantChains.exists_invariant_flag_iff`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/InvariantChains.invariant_subspaces_count`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/PrimePowerDegree.tower_eq_ker_and_trace`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/StableChains.galois_stable_isChain_iff`
- Dependency: [D5/S3/LinearAlgebra/GaloisSubspaces/InvariantChains](InvariantChains.md)
- Dependency: [D5/S3/LinearAlgebra/GaloisSubspaces/PrimePowerDegree](PrimePowerDegree.md)
- Dependency: [D5/S3/LinearAlgebra/GaloisSubspaces/StableChains](StableChains.md)
