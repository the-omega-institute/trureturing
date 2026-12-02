---
slug: haoming-wang-2024-quasi-prime-conjecture-5-3
bibkey: wang2024primematrix
doi: 10.48550/arXiv.2408.00627
url: https://arxiv.org/abs/2408.00627v1
triage: theorem
motivation_gids:
  - D5/S3/Zeros/GRH/Lib/General/LinearAlgebra/BlockMatrices.inclMatrix_transpose_mul
---

# Wang's orthogonal quasi-prime decomposition

## Problem

Haoming Wang's Conjecture 5.3 states, “Every n × n matrix where n is an even natural number greater than 2 is the sum of two orthogonal quasi-prime matrices.” Definition 5.1 calls an $m\times n$ matrix semi-prime when $\min(m,n)$ is prime. Definition 5.2 calls a matrix quasi-prime when it is a product of two quasi-invertible semi-prime matrices. For two square matrices $X,Y$, the text defines orthogonality by both $XY^*=0$ and $X^*Y=0$. [Haoming Wang, *Factorization of a prime matrix in even blocks*, arXiv:2408.00627v1, §5, printed p. 8](https://arxiv.org/pdf/2408.00627v1#page=8)

For $d\le D$, write $J_{D,d}=\begin{pmatrix}I_d\\0\end{pmatrix}$ for inclusion into the first $d$ coordinates and $P_{d,D}=[I_d\ \ 0]$ for projection onto those coordinates. The displayed left condition for $A\in K^{m\times n}$ is $BA=P_{m,n}$ with $B\in K^{m\times m}$ and $m\le n$. The right condition is $AC=J_{m,n}$ with $C\in K^{n\times n}$ and $n\le m$. The dimension inequalities make the displayed identity blocks fit. The paper calls $A$ quasi-invertible when exactly one side exists. At equality one square identity forces ordinary invertibility and hence both sides. Section 5 leaves the field implicit. The proof applies over any commutative field $K$ with involution, with $^*$ its matrix adjoint, including transpose over $\mathbb R$ and conjugate transpose over $\mathbb C$. In this notation $P_{d,D}J_{D,d}=I_d$ and $J_{D,d}^*=P_{d,D}$. [Inverse paragraph and Definitions 5.1–5.2](https://arxiv.org/pdf/2408.00627v1#page=8)

## Motivation

The original issue proposed the nonzero rank-one target $E_{11}=\operatorname{diag}(1,0,0,0)$ in order four. Testing $I_4$ as well isolates a second obstruction, since $I_4$ has full rank and $4=2+2$ provides a prime partition of its order. Matrix units here use one-based indices. [Original issue #37238](https://github.com/the-omega-institute/trureturing/issues/37238)

The existing inclusion-matrix lemma identifies left multiplication by the transpose of a coordinate inclusion with restriction to the selected rows. The leading-coordinate projection below uses this same operation. [Frozen `inclMatrix_transpose_mul` source](../D5/S3/Zeros/GRH/Lib/General/LinearAlgebra/BlockMatrices.lean#L38)

## Gap

The proof of Theorem 5.7 calls both singular-value blocks in (5.2) invertible. On a rank-one input at most one singular value is positive, while each block has size at least two. Even with full rank, orthonormality of the singular vectors supplies ordinary rectangular inverses only. For instance, the second left block for $I_4$ with standard singular vectors and a $2+2$ split is $T=[e_3\ e_4]$. It satisfies $T^*T=I_2$, but every $TC$ with $C\in K^{2\times2}$ has its first two rows zero and therefore differs from $J_{4,2}$. Likewise every $BT^*$ with $B\in K^{2\times2}$ has its first two columns zero and differs from $P_{2,4}$. [Theorem 5.7 and displayed equations (5.1)–(5.2)](https://arxiv.org/pdf/2408.00627v1#page=9)

## Route

**The rectangular identities determine the support.** Let $X=UV$ be a quasi-prime matrix of order $n$, where $U\in K^{n\times k}$ and $V\in K^{k\times n}$. At even $n>2$, the order is composite. If $k\ge n$, the smaller dimension of both factors would be $n$, violating semi-primality. Thus $k<n$ and $k$ is prime. The dimensions force the right condition for $U$ and the left condition for $V$. With $J=J_{n,k}$ and $P=P_{k,n}$, the equations are
$$
UC=J,\qquad BV=P,\qquad B,C\in K^{k\times k}.
$$
Multiplication by the complementary coordinate maps gives $(PU)C=I_k$ and $B(VJ)=I_k$. Both are products of square matrices over a field, so $B,C$ are invertible. Consequently
$$
U=JC^{-1},\qquad V=B^{-1}P,\qquad X=JHP,\qquad H=C^{-1}B^{-1}\in\mathrm{GL}_k(K).
$$
The matrix $X$ has rank $k$ and vanishes outside the leading $k\times k$ block. Conversely, for every prime $k<n$ and $H\in\mathrm{GL}_k(K)$, the factors $JH$ and $P$ satisfy the printed conditions with witnesses $H^{-1}$ on the right and $I_k$ on the left. The other sides are excluded by the dimensions. This proves the classification for the orders in Conjecture 5.3. It also proves the same classification for every composite $n$, and the conclusion survives admitting both sides at equal dimensions because $k=n$ is excluded by semi-primality.

**Both orthogonality products are nonzero.** Write two such matrices as $X=J_{n,p}HP_{p,n}$ and $Y=J_{n,q}GP_{q,n}$ with $H,G$ invertible. Let $D=P_{p,n}J_{n,q}$. It retains the common leading coordinates, so $\operatorname{rank}D=\min(p,q)>0$. Compress the adjoint products on the left by $P_{p,n}$ and on the right by $J_{n,q}$. Direct multiplication gives
$$
\begin{aligned}
P_{p,n}XY^*J_{n,q}&=HDG^*,\\
P_{p,n}X^*YJ_{n,q}&=H^*DG.
\end{aligned}
$$
Both compressed products have rank $\min(p,q)$ because the outside factors are invertible. Therefore neither original product vanishes. For every even $n>2$ and every $A\in K^{n\times n}$, the orthogonal pair required to express $A$ as a sum does not exist.

**The order-four counterexamples.** The universal obstruction applies to $0_{4\times4}$, $E_{11}$ and $I_4$. The possible intermediate dimensions at order four are 2 and 3. Every literal summand therefore has fourth row and column zero, so even without orthogonality a sum cannot equal $I_4$ or the rank-one matrix $E_{44}$. The original $E_{11}$ witness also has a direct proof over $\mathbb R$ and $\mathbb C$. If $X+Y=E_{11}$, each column of $Y$ after the first is minus the corresponding column $x_j$ of $X$. The $(j,j)$ entry of $X^*Y$ is then $-\|x_j\|^2$. Its vanishing forces $x_j=0$ for $j>1$, so $X$ has rank at most one, contrary to its prime rank.

**The rank condition under ordinary rectangular inverses.** In the comparison problem, replace the padded equations by the usual condition of full smaller rank and keep both orthogonality equations over $\mathbb R$ or $\mathbb C$. For even $n>2$ a product through a prime $k<n$ then has rank $k$, since its wide factor is surjective and its tall factor injective. Conversely a matrix of prime rank $k$ has such a factorization by a thin singular-value decomposition, with its $k$ positive singular values absorbed into one factor.

If both orthogonality equations hold, the images of $X$ and $Y$ are orthogonal by $X^*Y=0$, hence $\ker(X+Y)=\ker X\cap\ker Y$. By $XY^*=0$, the images of $X^*$ and $Y^*$ are also orthogonal. Their direct sum is the orthogonal complement of $\ker X\cap\ker Y$, so $\operatorname{rank}(X+Y)=\operatorname{rank}X+\operatorname{rank}Y$. Conversely, if $r=\operatorname{rank}A=p+q$ for primes $p,q$, partition the $r$ positive singular terms into groups of sizes $p,q$. The associated left and right singular vectors are orthogonal across groups, giving both zero products and summands of ranks $p,q$.

The comparison problem therefore has a decomposition exactly when the *rank* of the target is a sum of two primes. Restricting that problem to invertible targets recovers the ambient-order condition, and quantifying over all even $n>2$ recovers binary Goldbach. The literal fixed-order implication from a prime partition already fails at $4=2+2$. Since the literal universal matrix assertion is false, the printed global biconditional has the same truth value as the negation of binary Goldbach. The matrix proof settles only its matrix side. [Wang, Theorem 5.7](https://arxiv.org/pdf/2408.00627v1#page=9) · [Binary Goldbach statement](https://mathworld.wolfram.com/GoldbachConjecture.html)

## Falsifier

An orthogonal pair of literal quasi-prime matrices in any allowed order would contradict the compression formulas. In order four, a pair summing to the registered $E_{11}$ would already contradict the direct rank argument.

## Evidence

GitHub user loning recorded the $E_{11}$ candidate in the original issue. The registration states that the candidate predates registration of its independent verification and concerns the real $E_{11}$ test. The two entries in its prediction record are forecasts. [Original issue](https://github.com/the-omega-institute/trureturing/issues/37238) · [Independent verification registration](https://github.com/the-omega-institute/trureturing/issues/37238#issuecomment-7303029187)

The external standalone Lean file embedded in the PR body checks that both adjoint products are nonzero for every pair of literal quasi-prime summands at each allowed order. It also checks nondecomposability for every target at those orders. Its `rank_one_witness` at index `0` gives the order-four $E_{11}$ witness over both $\mathbb R$ and $\mathbb C$. The coordinate classification and the comparison with ordinary rectangular inverses are proved above in prose. [Standalone Lean source and replay](https://github.com/the-omega-institute/trureturing/pull/37276) · [Public written proof](https://github.com/the-omega-institute/trureturing/issues/37238#issuecomment-7303607988) · [Source record](../Library/LinearAlgebra/wang2024primematrix.md)

## Triage

This is the literal refutation of one named conjecture in the 2024 preprint. Guoqing Wang's similarly numbered conjecture about semigroup rings has its own source and issue. [Guoqing Wang, arXiv:2509.18724v1](https://arxiv.org/abs/2509.18724v1) · [Separate issue #23871](https://github.com/the-omega-institute/trureturing/issues/23871)

## ASSUMED-UNVERIFIED

The bounded bibliographic checks located no journal version or prior full treatment of this conjecture. The citing-work coverage is incomplete, and priority remains unverified. [Publication and citation evidence](../Library/LinearAlgebra/wang2024primematrix.md)
