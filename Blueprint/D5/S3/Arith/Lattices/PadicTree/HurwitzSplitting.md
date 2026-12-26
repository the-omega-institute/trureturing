# Integral matrices for Hurwitz quaternions

## Abstract

At an odd prime the rational quaternions embed into the two by two matrices over the p-adic numbers so that the Hurwitz quaternions become integral matrices, and divisibility by p can be read from the entries.

A rational quaternion is a sum $a+bi+cj+dk$ with rational coefficients, where $i^{2}=j^{2}=k^{2}=-1$ and $ij=k=-ji$. Its conjugate $\overline{x}$ has the opposite signs at $i$, $j$ and $k$, and its reduced norm $\operatorname{N}(x)=x\overline{x}=a^{2}+b^{2}+c^{2}+d^{2}$ is multiplicative. The Hurwitz order $\mathcal{H}$ is the ring of quaternions whose four coefficients are all integers or all halves of odd integers, and $\mathcal{H}[1/p]$ is the ring of quaternions that some power of $p$ carries into $\mathcal{H}$.

Over the field $\mathbb{Q}_{p}$ of $p$-adic numbers with $p$ odd, quaternions can be replaced by two by two matrices. The $p$-adic integers $\mathbb{Z}_{p}$ are the numbers of absolute value at most one, and $\operatorname{v}$ is the valuation.

**Definition 1.1 (Integral splittings).**

$$\begin{aligned}&\forall (p : \mathbb{N})[\operatorname{Fact}(\operatorname{Prime}(p))](\varphi : \operatorname{RingHom}(\mathbb{H}(\mathbb{Q}), \operatorname{Mat}_{2}(\mathbb{Q}_{p}))),\\&\quad \operatorname{Integral}(\varphi) \Leftrightarrow \forall (x : \mathbb{H}(\mathbb{Q})),\;x \in \mathcal{H} \Rightarrow \forall (i, j : \{0, 1\}),\;\lvert \varphi(x)_{ij} \rvert \leq 1\end{aligned}$$

*Formalization.* `D5/S3/Arith/Lattices/PadicTree/HurwitzSplitting.IsIntegralSplitting` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A splitting is a ring homomorphism from the rational quaternions to the matrices. It is integral if every Hurwitz quaternion is mapped to a matrix with entries in $\mathbb{Z}_{p}$.

**Theorem 1.2 (Reduced trace and norm in matrix form).**

$$\begin{aligned}&\forall (p : \mathbb{N})[\operatorname{Fact}(\operatorname{Prime}(p))](\varphi : \operatorname{RingHom}(\mathbb{H}(\mathbb{Q}), \operatorname{Mat}_{2}(\mathbb{Q}_{p})))(x : \mathbb{H}(\mathbb{Q})),\\&\quad \operatorname{tr}(\varphi(x))=2\operatorname{Re}(x) \land \operatorname{det}(\varphi(x))=\operatorname{N}(x)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/PadicTree/HurwitzSplitting.trace_det` (`✓ std3`). ∎

*Citation.* John Voight (2021). *Quaternion Algebras*. DOI: [10.1007/978-3-030-56694-4](https://doi.org/10.1007/978-3-030-56694-4). URL: <https://link.springer.com/book/10.1007/978-3-030-56694-4>.

*Commentary.*

Every quaternion satisfies $x^{2}-2\operatorname{Re}(x)x+\operatorname{N}(x)=0$, and every two by two matrix satisfies the corresponding equation with its trace and determinant. The map $\varphi$ is injective, since the quaternions have no nontrivial ideals. If $x$ is not rational, then $\varphi(x)$ is not a scalar matrix, and comparing the two equations gives the claim. For rational $x$ it is clear.

**Definition 1.3 (The content of a quaternion).**

$$\begin{aligned}&\forall (p : \mathbb{N})(x : \mathbb{H}(\mathbb{Q})),\;\operatorname{c}_{p}(x)=\operatorname{sup}\{c \in \mathbb{Z} \mid p^{-c}x \in \mathcal{H}\}\end{aligned}$$

*Formalization.* `D5/S3/Arith/Lattices/PadicTree/HurwitzSplitting.content` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is the exponent of the largest power of $p$ by which $x$ can be divided inside the Hurwitz order. It is negative when $x$ itself is not integral at $p$. If the set is empty or has no largest element, the value is zero by convention.

**Theorem 1.4 (The content from the matrix).**

$$\begin{aligned}&\forall (p : \mathbb{N})[\operatorname{Fact}(\operatorname{Prime}(p))](\varphi : \operatorname{RingHom}(\mathbb{H}(\mathbb{Q}), \operatorname{Mat}_{2}(\mathbb{Q}_{p}))),\;\operatorname{Integral}(\varphi) \Rightarrow \forall (x : \mathbb{H}(\mathbb{Q})),\;x \in \mathcal{H}[1/p] \Rightarrow x \neq 0 \Rightarrow\\&\quad (\forall (c : \mathbb{Z}),\;p^{-c}x \in \mathcal{H} \Leftrightarrow c \leq \operatorname{c}_{p}(x))\\&\quad \land \operatorname{c}_{p}(x)=\operatorname{min}\{\operatorname{v}(\varphi(x)_{ij}) \mid i, j \in \{0, 1\},\;\varphi(x)_{ij} \neq 0\}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/PadicTree/HurwitzSplitting.isLeast_content` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An element of $\mathcal{H}[1/p]$ lies in $\mathcal{H}$ exactly when its matrix is integral. One direction is the definition of an integral splitting. For the other, suppose that the matrix of $y$ is integral. Then so are the matrices of $yi$, $yj$ and $yk$, and their traces are twice the coefficients of $y$ up to sign. So these numbers have no $p$ in the denominator. Since $p$ is odd, the condition on the halves is not affected.

That $p$ is odd need not be assumed. By the last theorem on this page there is no integral splitting at $p=2$.

The minimum does not depend on the integral splitting.

**Theorem 1.5 (Integral splittings exist exactly at odd primes).**

$$\begin{aligned}&\forall (p : \mathbb{N})[\operatorname{Fact}(\operatorname{Prime}(p))],\;((\exists (\alpha, \beta : \mathbb{Z}_{p}),\;\alpha^{2}+\beta^{2}=-1) \Leftrightarrow p \neq 2)\\&\land (\forall (\alpha, \beta : \mathbb{Z}_{p}),\;\alpha^{2}+\beta^{2}=-1 \Rightarrow \exists (\varphi : \operatorname{RingHom}(\mathbb{H}(\mathbb{Q}), \operatorname{Mat}_{2}(\mathbb{Q}_{p}))),\;\operatorname{Integral}(\varphi) \land \forall (\sigma : \operatorname{RingHom}(\mathbb{H}(\mathbb{Q}), \operatorname{Mat}_{2}(\mathbb{Q}_{p}))),\\&\quad (\sigma(i)=[[0, 1], [-1, 0]] \land \sigma(j)=[[\alpha, \beta], [\beta, -\alpha]]) \Leftrightarrow \sigma=\varphi)\\&\land ((\exists (\varphi : \operatorname{RingHom}(\mathbb{H}(\mathbb{Q}), \operatorname{Mat}_{2}(\mathbb{Q}_{p}))),\;\operatorname{Integral}(\varphi)) \Leftrightarrow p \neq 2)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/PadicTree/HurwitzSplitting.exists_integralSplitting` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Matrices are written as lists of rows. For a solution of $\alpha^{2}+\beta^{2}=-1$ the two matrices satisfy the relations of $i$ and $j$, so exactly one splitting has these values.

If $p$ is odd, the squares modulo $p$ and the numbers $-1-b^{2}$ modulo $p$ together have more than $p$ members, so the equation has a solution modulo $p$, which lifts to $\mathbb{Z}_{p}$ by Newton approximation. For $p=2$ there is no solution, because a sum of two squares is never $3$ modulo $4$.

The last line says more: at $p=2$ there is no integral splitting of any form. The images of $i$ and $j$ would be two integral matrices of trace zero and determinant one whose product has trace zero. Already modulo four no two matrices are like this.

## References

- Truth anchor: `D5/S3/Arith/Lattices/PadicTree/HurwitzSplitting.IsIntegralSplitting`
- Truth anchor: `D5/S3/Arith/Lattices/PadicTree/HurwitzSplitting.content`
- Truth anchor: `D5/S3/Arith/Lattices/PadicTree/HurwitzSplitting.exists_integralSplitting`
- Truth anchor: `D5/S3/Arith/Lattices/PadicTree/HurwitzSplitting.isLeast_content`
- Truth anchor: `D5/S3/Arith/Lattices/PadicTree/HurwitzSplitting.trace_det`
- Dependency: [D5/S0/Computability/SinglePrimeQuaternion/Machine](../../../../S0/Computability/SinglePrimeQuaternion/Machine.md)
- Dependency: [D5/S3/Arith/Lattices/PadicTree/LatticeTree](LatticeTree.md)
