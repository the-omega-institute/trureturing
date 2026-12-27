# When Do the Stable Subspaces Form a Chain?

## Abstract

The subspaces stable under a finite Galois group form a chain exactly when the group is cyclic and its order is a power of the characteristic exponent.

A Galois group acts on the vector space $L$ over $K$, and one may ask which subspaces it preserves. In the simplest possible situation these subspaces are nested, one inside the other. This section determines when that happens, first for cyclic groups and then for all finite groups.

Here $[L : K]$ is the dimension of $L$ over $K$, and $\operatorname{Sub}_{K}(L)$ is the set of $K$-linear subspaces of $L$. A set of subspaces is a chain when any two of its members are comparable by inclusion. The characteristic exponent $\operatorname{expchar}(K)$ is $1$ in characteristic zero and equals the characteristic otherwise.

**Theorem 1.1 (Invariant subspaces in prime power degree).**

$$\begin{aligned}&\forall K\text{ field} , \;\forall L/K\text{ finite Galois} , \;\forall \sigma \in \operatorname{Gal}(L/K), \;\forall p \in \mathbb{N}, \;\forall a \in \mathbb{N},\\&\quad \langle \sigma \rangle = \operatorname{Gal}(L/K) \land p = \operatorname{expchar}(K) \land [L : K] = p^{a} \Rightarrow\\&\quad \quad \forall V \in \operatorname{Sub}_{K}(L), \;(\sigma(V) \subseteq V \Leftrightarrow \exists k \in \mathbb{N}, \;k \leq [L : K] \land V = \ker(\sigma - 1)^{k})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/GaloisSubspaces/StableChains.invariant_iff_exists_ker_pow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Peter Webb (2016). *A Course in Finite Group Representation Theory*. DOI: [10.1017/CBO9781316677216](https://doi.org/10.1017/CBO9781316677216). URL: <https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf>.

*Commentary.*

Write $n = p^{a}$ for the degree. In characteristic $p$ one has $X^{n} - 1 = (X - 1)^{n}$, whose monic divisors are the powers $(X - 1)^{k}$ with $0 \leq k \leq n$. So `D5/S3/LinearAlgebra/GaloisSubspaces/CyclicExtensions.cyclic_invariant_subspaces` leaves only the kernels of the powers of $\sigma - 1$. They form a chain with one member of each dimension, by `D5/S3/LinearAlgebra/GaloisSubspaces/CyclicExtensions.ker_sub_one_pow`. In characteristic zero the hypothesis on the degree means $L = K$.

For the group algebra of a cyclic group of order $p^{a}$ over a field of characteristic $p$ it is a standard fact that the submodules form a single chain. By the normal basis theorem $L$ is a copy of the group algebra of its Galois group.

**Theorem 1.2 (Finite Galois groups with nested stable subspaces).**

$$\begin{aligned}&\forall K\text{ field} , \;\forall L/K\text{ finite Galois} , \;\forall p \in \mathbb{N}, \;p = \operatorname{expchar}(K) \Rightarrow\\&\quad (\{ V \in \operatorname{Sub}_{K}(L) \mid \forall g \in \operatorname{Gal}(L/K), \;g(V) \subseteq V \}\text{ is a chain} \\&\quad \quad \Leftrightarrow \operatorname{Gal}(L/K)\text{ is cyclic}  \land \;\exists a \in \mathbb{N}, \;\lvert \operatorname{Gal}(L/K) \rvert = p^{a})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/GaloisSubspaces/StableChains.galois_stable_isChain_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In characteristic zero the condition says that the Galois group is trivial. For finite fields it says that the degree is a power of the characteristic. Stable subspaces need not be fields. If $p$ is a prime, then in a chain of $p^{a} + 1$ subspaces only $a + 1$ are intermediate fields, by `D5/S3/LinearAlgebra/GaloisSubspaces/CyclicExtensions.ker_sub_one_pow_isField_iff`.

One direction is the previous theorem. For the other let $G$ be the group and let $b_{t}$, for $t \in G$, be a normal basis, so that $g(b_{t}) = b_{gt}$. For a subgroup $H$ let $V_{H}$ be the set of elements whose coordinates are constant on every coset $gH$. It is stable, and $V_{H} \subseteq V_{U}$ holds exactly when $U \subseteq H$. If the stable subspaces form a chain, then so do the subgroups of $G$, and a finite group whose subgroups form a chain is cyclic. Now `D5/S3/LinearAlgebra/GaloisSubspaces/CyclicExtensions.cyclic_invariant_subspaces` applies. Two different monic irreducible factors of $X^{\lvert G \rvert } - 1$ would give two incomparable subspaces, so $X - 1$ is the only such factor. Its multiplicity is the largest power of $p$ that divides $\lvert G \rvert$, so $\lvert G \rvert$ is a power of $p$.

## References

- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/CyclicExtensions.cyclic_invariant_subspaces`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/CyclicExtensions.ker_sub_one_pow`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/CyclicExtensions.ker_sub_one_pow_isField_iff`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/StableChains.galois_stable_isChain_iff`
- Truth anchor: `D5/S3/LinearAlgebra/GaloisSubspaces/StableChains.invariant_iff_exists_ker_pow`
- Dependency: [D5/S3/LinearAlgebra/GaloisSubspaces/CyclicExtensions](CyclicExtensions.md)
