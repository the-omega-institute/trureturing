---
slug: garcia-marco-2025-toeplitz-three
bibkey: garciamarco2025toeplitzfactors
doi: 10.48550/arXiv.2506.16432
url: https://arxiv.org/abs/2506.16432v1
triage: theorem
motivation_gids:
  - D5/S3/Quantum/Matrix/Toeplitz/FactorizationRefutation.result
---

# Three ordinary Toeplitz factors in dimension three

## Problem

García-Marco, Márquez-Corbella and Seco define the ordinary Toeplitz number as the least positive length of an ordered product of same-size ordinary Toeplitz matrices, and $\operatorname{Toep}_n$ as its maximum over complex $n\times n$ matrices (Introduction, equation (1), and Proposition 3.1). Conjecture 5.3 (§5.3, p. 17) proposes $\operatorname{Toep}_n=\lceil n/2\rceil+1$ for every $n>1$. The dimension-three specialization is the target of this dossier. [arXiv:2506.16432v1](https://arxiv.org/pdf/2506.16432v1)

$$
\operatorname{Toep}_3=3.
$$

For $A\in\mathbb C^{3\times3}$, define

$$
t(A)=\min\{k\in\mathbb N_{>0}:\exists T_1,\ldots,T_k\in\mathbb C^{3\times3},\ A=T_1\cdots T_k,\quad (T_a)_{ij}=(T_a)_{i+1,j+1}\ (1\le i,j\le2,\ 1\le a\le k)\}.
$$

The supplementary conclusions are $\max_{A\in\mathrm{GL}_3(\mathbb C)}t(A)=3$ and $\max_{\det A=0}t(A)=3$. The identity is Toeplitz, so an upper bound of three is equivalent to the existence of a product of exactly three factors. Invertible inputs necessarily have invertible factors by multiplicativity of the determinant. All matrices, including zero, are in the ambient carrier. The name $\operatorname{Toep}_3^{\mathrm{Inv}}$ is from §5.2.

## Motivation

The original paper gives $3\leq\operatorname{Toep}_3\leq4$. Its Proposition 4.5 gives the rank-two upper bound four, and its Section 4.1 identifies rank two as the remaining singular stratum after the rank-one construction. The dimension-three proof addresses that stratum and gives a separate construction for every invertible input. The prospective problem and the restricted zero-first-row conjecture are recorded in [issue #36972](https://github.com/the-omega-institute/trureturing/issues/36972) and its [registered event](https://github.com/the-omega-institute/trureturing/issues/36972#issuecomment-7297230992).

The motivation GID `D5/S3/Quantum/Matrix/Toeplitz/FactorizationRefutation.result` shares the definition `IsOrdinaryToeplitz` with this proof. The frozen refutation concerns Conjecture 5.1's uniform single-left-multiplier assertion. [Source](../D5/S3/Quantum/Matrix/Toeplitz/FactorizationRefutation.lean)

## Gap

The source's Theorem 3.2 proves the exact lower-bound family for diagonal matrices. Theorem 4.6 stops at $3\leq\operatorname{Toep}_3\leq4$. Ye and Lim prove generic length $\lfloor n/2\rfloor+1$ and an all-invertible bound $2\lfloor n/2\rfloor+2$, which specialize at $n=3$ to generic length two and invertible length at most four. Ju and Kim repeat the diagonal obstruction and study exact and border factorization length. Their Example 3.14 expressly leaves the precise maximal Toeplitz factorization length undetermined.

The bounded dimension-three search found no additional published proof of the uniform bound for rank two, invertibles, or all complex $3\times3$ matrices. The all-dimensions search is a separate reading. See the [verified literature note](../Library/Eigenstructure/garciamarco2025toeplitzfactors.md) for search coverage, citation locators, and limitations.

## Route

For rank zero use $0,I,I$. For rank one write $A=uv^{\mathsf T}$ and choose Toeplitz matrices $L,R$ with first column $u$ and last row $v^{\mathsf T}$ respectively. Then $LE_{13}R=A$. This is the original authors' rank-one construction in equivalent matrix-unit form.

For rank two the proof splits on the outer rows and columns. When all four are nonzero, choose $r$ in the row space outside the span of the first row and the kernel of first-coordinate evaluation. On the affine line $s_3=r_1\ne0$, choose $s$ outside the spans of $r$ and the last row. The nonzero last column makes the affine line nonempty, and each forbidden linear line meets it in at most one point. Writing the rows as $ar+bs,dr+es,gr+hs$ gives $b,g\ne0$ and the factors

$$
\begin{pmatrix}1&d/g&a/g\\e/b&1&d/g\\h/b&e/b&1\end{pmatrix}
\begin{pmatrix}0&0&b\\0&0&0\\g&0&0\end{pmatrix}
\begin{pmatrix}r_1&r_2&r_3\\s_2&r_1&r_2\\s_1&s_2&r_1\end{pmatrix}.
$$

Their product has precisely those three rows. Otherwise, transposition and simultaneous reversal reduce to a zero first row, with remaining independent rows $u,v$. Let $S$ be the lower shift, $C$ the cyclic upper shift and $f_z=(1,z,z^2)^{\mathsf T}$ for $z^3=1$. Use $D=\operatorname{diag}(1,2,4)$ when necessary to conjugate the right kernel away from the three Fourier lines. For at least one $q\in\{0,1,2,3\}$ all three $(v-qu-uC)f_z$ are nonzero, since each root excludes at most one value of $q$. The circulant $H$ with those eigenvalues is invertible. Put $x=uH^{-1}$ and $y=(v-qu)H^{-1}$. The equality $y-xC=e_1^{\mathsf T}$ gives $y_2=x_1$ and $y_3=x_2$, so $x,y$ are the first two rows of an ordinary Toeplitz matrix $T$. The transformed matrix is $(S+qS^2)TH$. Undoing conjugation, transposition and reversal preserves ordinary Toeplitz products. This covers every rank-two input, including exceptional Fourier kernel lines.

For rank three let $P_t=S+tE_{13}$ and $X=P_uA-AP_v$. The determinant $\det X$ is a polynomial $a+bu+cv+duv$. Choose a zero with distinct shifts when possible. For a nonzero constant determinant, simultaneous reversal changes it to a multiple of $uv$ and gives a zero with distinct shifts. When the polynomial is a nonzero multiple of $v-u$, choose a common nonzero shift away from the finitely many eigenvector parameters of a nonscalar $A$. The scalar case is already Toeplitz. For the chosen shifts the displacement has rank at most two. On its column and row spaces the relevant spectral tests for invertibility of the Toeplitz polynomials in $P_u,P_v$ are nonzero functionals (for a zero shift use the triangular diagonal test). Rank two admits a decomposition $X=\ell r'+\ell' h$ with $\ell,h$ passing every test, by avoiding finitely many lines in its two-dimensional factorization coordinates. Rank one uses its spanning column and row, and rank zero gives an already Toeplitz input. Choose invertible Toeplitz polynomials $L,H$ with $Le_1=\ell$ and $e_3^{\mathsf T}H=h$ for the positive displacement ranks. Then $L^{-1}XH^{-1}$ is supported on the first row and last column. It equals $P_uT-TP_v$ for $T=L^{-1}AH^{-1}$. The vanishing interior $2\times2$ submatrix is exactly the adjacent-diagonal Toeplitz condition on $T$. This yields $A=LTH$ with all three factors invertible.

Finally, the original Theorem 3.2 excludes two factors for both $\operatorname{diag}(1,2,3)$ and $\operatorname{diag}(0,1,2)$. Identity padding excludes one factor as well. Both witnesses attain the uniform bound, so the maximum is three over the full carrier, invertibles, singular matrices, and the rank-two stratum. [Full proof](https://github.com/the-omega-institute/trureturing/issues/36972#issuecomment-7299400858)

## Falsifier

An actual complex $3\times3$ matrix with no three-factor decomposition would refute the upper bound. A proof must cover all ranks, the zero outer row and column cases, exceptional Fourier kernel lines, and every displacement-shift case. The lower-bound claims require excluding all products of at most two ordinary Toeplitz matrices for the respective diagonal witnesses. A prior exact theorem would change the literature classification.

## Evidence

The theorem `ToeplitzAllRanksThree.sharp_factor_count` has type

```lean
IsGreatest (Set.range toeplitzNumber) 3 ∧
  IsGreatest (toeplitzNumber '' {A : Mat3 | IsUnit A}) 3 ∧
  IsGreatest (toeplitzNumber '' {A : Mat3 | ¬ IsUnit A}) 3
```

Here `Mat3 := Matrix (Fin 3) (Fin 3) ℂ` and `toeplitzNumber` uses `Nat.find` with `HasToeplitzDecomposition A k`, whose definition is `0 < k ∧ ∃ F : Fin k → Mat3, (∀ i, IsOrdinaryToeplitz (F i)) ∧ A = (List.ofFn F).prod`. The portable proof report records a successful scoped replay with the pinned Mathlib backend and the axiom closure `propext`, `Classical.choice`, `Quot.sound`. [All ranks](../D5/S3/LinearAlgebra/Matrix/ToeplitzAllRanksThree.lean) · [Rank two](../D5/S3/LinearAlgebra/Matrix/ToeplitzRankTwo.lean) · [Invertible inputs](../D5/S3/LinearAlgebra/Matrix/ToeplitzInvertibleThree.lean)

## Triage

Tier 1, `theorem`. The repo-derived proof settles the $n=3$ specialization of the explicitly numbered Conjecture 5.3. The actual upper bound and attained lower bounds also establish the two supplementary maxima. This improves the original four-factor upper bounds for the rank-two and invertible strata to three. The lower bounds, generic two-factor length and rank-one construction are literature-attested. The floor formula in the original paper's Conjecture 1.2 was already refuted by its authors at $n=3$.

| Existing result | Scope relevant here |
| --- | --- |
| García-Marco--Márquez-Corbella--Seco, Theorem 3.2 | Exact lower bound three for the stated diagonal family, including `diag(1,2,3)` and `diag(0,1,2)` |
| García-Marco--Márquez-Corbella--Seco, Proposition 4.5 and Theorem 4.6 | Rank-two upper bound four and $3\leq\operatorname{Toep}_3\leq4$ |
| Ye--Lim, Theorem 3.1 and Corollary 5.3 | Generic length two and invertible length at most four when $n=3$ |
| Ju--Kim, Example 3.14 and Corollary 4.19 | Repeated diagonal obstruction, border-length distinction, and displacement-rank lower-bound machinery |

## ASSUMED-UNVERIFIED

The bounded search leaves publication priority unverified. The supplied scoped Mathlib replay is portable proof evidence. Canonical admission, escape audit and freeze require their own machine evidence. Higher dimensions in Conjecture 5.3 remain outside this proof. Conjectures 5.1 and 5.2 and any all-dimensional numerical gap are separate assertions.
