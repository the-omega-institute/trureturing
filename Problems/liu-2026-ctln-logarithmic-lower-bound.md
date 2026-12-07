---
slug: liu-2026-ctln-logarithmic-lower-bound
bibkey: liu2026unbounded
doi: 10.48550/arXiv.2612.00072
url: https://arxiv.org/abs/2612.00072v2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/SpectralGraph/CtlnCascade.cascade_charpoly
  - D5/S3/Combinatorics/SpectralGraph/CtlnCascade.cascade_resolvent_coordinate
---

# A logarithmic lower bound for the CTLN stability threshold

## Problem

Weida Liu asks in Section 5 whether $q^{*}(n)=\Omega(\log n)$, among other possible rates. Here $q^{*}(n)$ is the supremum of legal ratios $q=\delta(1-\varepsilon)/\varepsilon>1$ for which a nondegenerate, non-clique CTLN on exactly $n$ neurons has a linearly stable full-support fixed point. Liu sets $q^{*}(n)=1$ when the witness set is empty. The logarithmic question asks for $a>0$ and $n_0$ such that $q^{*}(n)\ge a\log n$ for every integer $n\ge n_0$. [Definition of the threshold](https://arxiv.org/html/2612.00072v2#S1) · [Section 5](https://arxiv.org/html/2612.00072v2#S5)

## Motivation

Liu's Theorem 1.1 gives eventual existence on every sufficiently large size at each fixed ratio in the stated range. An exponential upper bound on the sufficient size at the ratios $q=k-1$ makes the ratio grow with the prescribed network size. [Liu, Theorem 1.1](https://arxiv.org/html/2612.00072v2#S1.Thmtheorem1)

## Gap

The logarithmic lower bound needs quantitative control of the core weight and of the padding needed to preserve stability as $k$ grows. The core polynomial and the forced-coordinate identity supply the denominator and a numerator for the required resolvent estimate. The nearest comparison in Liu's discussion is Geneson's linear upper bound $q^{*}(n)\le n-2$. [Weighted cascade](https://arxiv.org/html/2612.00072v2#S3) · [Discussion](https://arxiv.org/html/2612.00072v2#S5) · [Geneson](https://arxiv.org/abs/2607.21396)

## Route

For $k\ge3$, take the weighted cascade with scale ratio $R=1024$ and fix $q=k-1$. Let $S(k)$ be the sum of the core weights and let $L(k)=16k^2U(k,k-1)$, where $U$ is the cascade level weight. The padding bound is $K_0(k)=10\cdot32^kL(k)^{14}$, and the size estimate is
\[
S(k)+K_0(k)\le 2^{640k}.
\]
For any $n\ge2^{640k}$, the integer $K=n-S(k)$ satisfies $K\ge K_0(k)$. Add a clone class of weight $K$, with zero non-edge column and a non-edge row supported only at the hub. Replace each class by a bidirected clique of its assigned size. Their sizes sum to exactly $n$, and the missing arc from the hub to core vertex 2 persists. [Liu, Lemmas 2.2–2.3](https://arxiv.org/html/2612.00072v2#S2)

On $\Re t\le-1/k$, the cascade characteristic polynomial and forced-coordinate estimates give invertibility of $tI-T_k$ and
\[
\left|t\,w^{\mathsf T}(tI-T_k)^{-1}\mathbf 1\right|<K,
\]
where $T_k$ is the effective core matrix and $w$ is the vector of core weights. The rank-one determinant factor for the padding compression therefore stays nonzero. The resulting positive stability of the compression yields positive stability of the quotient for sufficiently small $\varepsilon>0$. The positive limiting solve supplies a positive quotient solution for sufficiently small $\varepsilon>0$ as well. The quotient solution lifts to the full network, whose additional within-class directions have eigenvalue $\varepsilon$ in $I-W$.

Take $\delta=q\varepsilon/(1-\varepsilon)$ on the common interval of sufficiently small positive $\varepsilon<1$. Since $q>1$, these parameters are legal. The fixed-ratio determinant argument excludes only finitely many $\varepsilon$ for the full graph. Choosing outside that set enforces nondegeneracy at the exact same ratio. [Liu, Lemma 2.1](https://arxiv.org/html/2612.00072v2#S2.Thmtheorem1)

For $n\ge2^{1920}$, set $m=\lfloor\log_2 n\rfloor$ and $k=\lfloor m/640\rfloor=\lfloor\log_2(n)/640\rfloor$. Then $k\ge3$ and $2^{640k}\le n$. Using $\log 2\le1$ for the natural logarithm,
\[
\log n\le m+1\le640(k+1)\le1280(k-1).
\]
Thus the exact ratio $q=k-1$ is at least $\log(n)/1280$.

## Falsifier

The source comparison requires a binary zero-diagonal non-edge matrix on $\mathrm{Fin}\,n$, with row $i$ and column $j$ recording a missing arc from $j$ to $i$. An off-diagonal one makes the full support a non-clique. The parameter domain is $0<\varepsilon<1$, $\delta>0$ and $\varepsilon<\delta/(1+\delta)$, at the exact ratio $\delta(1-\varepsilon)/\varepsilon=q$. The matrix $A=\varepsilon I+(1-\varepsilon)J+(\delta+\varepsilon)N$ is the paper's $I-W$. At uniform input one, $Ax=\mathbf1$ with $x_i>0$ makes all threshold inputs positive and the Jacobian is $-A$. Hence the required linear stability is that all complex eigenvalues of $A$ have strictly positive real part. Nondegeneracy tests both the determinant of every nonempty principal block and the determinant after replacing each of its columns, one at a time, by the all-ones vector. Each test applies to the full graph. [Liu, Sections 1–2](https://arxiv.org/html/2612.00072v2#S2)

## Evidence

The canonical declaration address is D5/S3/Combinatorics/SpectralGraph/CtlnCascadeExactSize.exists_logarithmic_witnesses. Its statement quantifies over every natural $n$ at or above a single threshold and gives a real ratio $q$ satisfying both $a\log n\le q$ and the exact-size predicate D5/S3/Combinatorics/SpectralGraph/CtlnCascadeExactSize.HasWitness. Interpreting the matrix data by the conditions above puts $q$ in the set whose supremum is $q^{*}(n)$. The numerical lower bound for that supremum follows. [Issue #41210](https://github.com/the-omega-institute/trureturing/issues/41210)

## Triage

Theorem. The logarithmic lower-bound question of Section 5 is the claim addressed by the exact-size construction.

### What the settlement shows

D5/S3/Combinatorics/SpectralGraph/CtlnCascadeExactSize.exists_logarithmic_witnesses gives the constants $a=1/1280$ and $n_0=2^{1920}$, with $q=\lfloor\log_2(n)/640\rfloor-1$ in the construction. The selectable padding weight turns the stability estimate for a fixed core into an exact-size result for every $n$ above the threshold. This quantifies Liu's qualitative divergence. The asymptotic growth rate between the logarithmic lower bound and the cited linear upper bound is open here. [Section 5](https://arxiv.org/html/2612.00072v2#S5)

## ASSUMED-UNVERIFIED

The constants give a sufficient size and ratio. Their optimality and publication priority beyond the bounded literature search associated with issue #41210 are unverified. [Issue #41210](https://github.com/the-omega-institute/trureturing/issues/41210)
