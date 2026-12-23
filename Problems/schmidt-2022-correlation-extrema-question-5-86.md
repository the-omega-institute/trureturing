---
slug: schmidt-2022-correlation-extrema-question-5-86
bibkey: schmidt2022factorization
doi: 10.48550/arXiv.2209.12287
url: https://arxiv.org/abs/2209.12287v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/GoldenResource/HarmonicGammaTail
---

# A fixed kernel with an unattained infimum and unbounded finite scores in Schmidt’s Question 5.86

## Problem

In Question 5.86 of his 2022 Georgia Tech dissertation, Maxie Dion Schmidt asks for a generating function that attains a finite maximum or minimum of a correlation statistic for a fixed invertible lower triangular kernel $D$. The two classes are $C\in\mathbb Q[[q]]$ with $C(0)\ne0$ and $C\in\mathbb Z[[q]]$ with $C(0)=1$. For the fixed nonnegative integer kernel $D=I+2E_{21}$, neither extremum exists in either class on the domain where every printed row quotient is defined. The attainable finite values have infimum $1+1/(2\sqrt5)$ and are unbounded above. [Thesis note](../Library/Algebra/schmidt2022factorization.md) · [Notation 5.85, equation (1), and Question 5.86, printed pp. 79–80, PDF pp. 96–97](https://arxiv.org/pdf/2209.12287v1#page=96).

Write $c_k=[q^k]C(q)$, viewed as a real number, and $A=D^{-1}$, with $A$ determined by the compatible inverses of the finite leading square blocks. Put $S_n=\sum_{k=1}^n c_k^2$ and $W_n=\sum_{k=1}^n A(n,k)^2$. Equation (1) defines

$$
r_n(C,D)=\frac{\sum_{k=1}^n |c_k A(n,k)|}{n\sqrt{S_nW_n}},
\qquad R(C,D)=\sum_{n\ge1}r_n(C,D).
$$

The absolute value applies to each product inside the sum. The coefficient $c_0$ is absent from all three inner sums. In each class the attainable set consists of the real limits of the partial sums for series with every row denominator nonzero. Finiteness is a separate condition from row definedness. [Definition 4.80 and Proposition 4.81, printed pp. 74–75](https://arxiv.org/pdf/2209.12287v1#page=91) · [Equation (1)](https://arxiv.org/pdf/2209.12287v1#page=96).

## Motivation

The frozen theorem `harmonic_log_tail_lower` bounds the difference between the $N$th harmonic number and $\log N+\gamma$ from below for each $N\ge1$. Thus a positive multiple of a harmonic prefix gives a growing lower bound when the coefficients keep the normalized row contributions comparable to $1/n$. The proof below uses a dyadic comparison to show this divergence directly. [HarmonicGammaTail](../D5/S3/Arith/GoldenResource/HarmonicGammaTail.lean).

## Gap

Failure to attain an extremum requires more than a bound on each row. The lower bound must be strict for every admissible series yet sharp within each coefficient class. For the upper bound, a divergent single series would fall outside the set of finite values. The upper witnesses therefore need finite scores that exceed any given bound.

## Route

### Inverse and row domain

Here $E_{21}$ has its sole nonzero entry $1$ at $(2,1)$. The leading $1\times1$ block of $D$ is $(1)$. In every larger leading block $E_{21}^2=0$, and both products of $I+2E_{21}$ with $I-2E_{21}$ equal $I$. The blocks of $D$ are unit lower triangular with determinant $1$, and their inverses agree on overlap. Thus $A=I-2E_{21}$ and $W_2=5$, whereas $W_n=1$ for $n\ne2$.

Since $S_1=c_1^2$ and $S_n\ge c_1^2$ for all $n\ge1$, every denominator is nonzero exactly when $c_1\ne0$. Put $a=|c_1|>0$ and $b=|c_2|\ge0$. Then

$$
r_1=1,\qquad r_2=\frac{2a+b}{2\sqrt5\sqrt{a^2+b^2}},
\qquad r_n=\frac{|c_n|}{n\sqrt{S_n}}\quad(n\ge3).
$$

All rows are nonnegative. An admissible polynomial has degree at least one because $c_1\ne0$. Every row with $n>\max(\deg C,2)$ has zero numerator and a positive denominator. At degree one, $b=0$, so $r_2=1/\sqrt5$ and the only attainable score in either class is $R=1+1/\sqrt5$, attained for example by $C=1+q$.

### Exact lower endpoint

The square difference

$$
(2a+b)^2-(a^2+b^2)=3a^2+4ab>0
$$

gives $2a+b>\sqrt{a^2+b^2}$ since $2a+b>0$. Every finite total therefore exceeds $L=1+1/(2\sqrt5)$ by the first two rows alone.

For positive integers $T$, take $C_T(q)=1+q+Tq^2$. The polynomial lies in both classes. All rows from the third onward vanish, giving

$$
R(C_T,D)
=1+\frac{2+T}{2\sqrt5\sqrt{1+T^2}}
=1+\frac{1+2/T}{2\sqrt5\sqrt{1+1/T^2}}
\longrightarrow L .
$$

The same $L$ is the infimum in each class, and the strict inequality excludes a minimum. The witness already works at degree two.

### Unbounded finite values

For integers $N\ge3$, take $P_N(q)=1+\sum_{k=1}^N2^{k-1}q^k$. It lies in both classes, has $c_1=1$, and has zero rows after $N$. For $3\le n\le N$,

$$
S_n=\sum_{k=1}^n4^{k-1}=\frac{4^n-1}{3}<\frac43 c_n^2,
\qquad
r_n(P_N,D)>\frac{\sqrt3}{2n}.
$$

Consequently $R(P_N,D)>(\sqrt3/2)\sum_{n=3}^N1/n$. Every complete block $2^m\le n<2^{m+1}$ with $m\ge2$ contributes at least $1/2$ to the harmonic sum. These finite polynomial scores are unbounded above, so neither class has a maximum. Both witness families have nonnegative coefficients.

For a fixed degree ceiling $N\ge2$, all rows after $N$ vanish. Cauchy–Schwarz gives $\sum_{k=1}^n |c_k A(n,k)|\le\sqrt{S_nW_n}$, hence $r_n\le1/n$ and $R(C,D)\le H_N=\sum_{n=1}^N1/n$.

## Falsifier

A series in either stated class with $c_1\ne0$ and a finite total at or below $L$ would falsify the strict lower bound. A uniform upper bound across the scores of $P_N$ would falsify the upper witness argument. The infimum also depends on using the printed domain. If one assigns zero to every undefined prefix row, the constant $C(q)=1$ attains $0$ in both coefficient classes. Excluding constants from that extension still gives infimum $0$ since $1+q^N$ for $N\ge3$ has a sole positive contribution $1/N$. Every nonconstant has a positive contribution at its first nonzero positive-index coefficient because $A(n,n)=1$. Including $c_0^2$ in $S_n$ also gives $C(q)=1$ score $0$. Finite scores stay unbounded under both modifications. The original geometric witnesses apply unchanged for the zero assignment, and their modified energy with $c_0^2$ included is at most $2c_n^2$ for $3\le n\le N$.

## Evidence

Equation (1) specifies no value for a zero prefix norm. Example 5.87 uses a $c_0$-inclusive norm in a Lambert-series display, and its piecewise zero applies outside $1\le k\le n\le N$. Section 5.2 returns to a positive-index norm and includes a finite numerical entry for $C_{5,1}$, whose first positive exponent is $2$. Listing A.3 likewise uses the finite visualization routine on $(q^2;q^5)_\infty$, which has $c_1=0$. [Example 5.87](https://arxiv.org/pdf/2209.12287v1#page=97) · [Section 5.2](https://arxiv.org/pdf/2209.12287v1#page=98) · [Figure 5.2](https://arxiv.org/pdf/2209.12287v1#page=100) · [Listing A.3](https://arxiv.org/pdf/2209.12287v1#page=118).

The visualization routine in Listing A.2 and the deposited Mathematica source explicitly returns zero when $S_n=0$. For $S_n>0$ the code divides each entry by $n\sqrt{W_n/\sqrt{S_n}}$. For $C=1+4q$, its first row is $8$, whereas equation (1) gives $1$. The routine therefore implements a distinct normalization even on positive prefixes. The Georgia Tech deposit and the pinned arXiv edition agree at the cited equation, question, example and listing. [Listing A.2, lines 104–126](https://arxiv.org/pdf/2209.12287v1#page=115) · [Deposited Mathematica package](https://repository.gatech.edu/server/api/core/bitstreams/228aefb8-fded-4fdb-b596-21e259e39d4e/content) · [Georgia Tech dissertation](https://hdl.handle.net/1853/67248).

The public written proof gives the row-domain argument, both polynomial constructions, and the dependence of the lower endpoint on the zero-prefix convention. [Written proof](https://github.com/the-omega-institute/trureturing/issues/37541#issuecomment-7311195407).

### Schmidt’s proposed optimizer and related conjectures

In §5.3.1, Schmidt motivates $C(q)=(q;q)_\infty$ as a qualitatively “canonically best” choice for Lambert-series factorizations, whose matrices depend on $C$ with $C(0)\ne0$ and are independent of the input arithmetic function. Definition 5.91 introduces the Euler transform behind this heuristic. Conjecture 5.93 suggests expansions built from the weighted row sums $\sum_{k=1}^n kD(n,k)$. Conjecture 5.94 proposes an equivalence between maximizing or minimizing two signed cross-correlations, one using the coefficients of $C$ with $D^{-1}$ and the other using the coefficients of $C^{-1}$ with $D$. Both use signed numerators. Equation (1) sums absolute products. [§5.3.1 and Definition 5.91, printed pp. 85–86](https://arxiv.org/pdf/2209.12287v1#page=102) · [Conjectures 5.93–5.94, printed pp. 87–88](https://arxiv.org/pdf/2209.12287v1#page=104).

Conjecture 5.92 proposes an optimizer for equation (1) using Schmidt’s column product
$$
C(q):=\prod_{k\ge1}\left(\sum_{j\ge0}D(j+k-1,k)q^j\right)^{-1}.
$$
With the zero extension above the diagonal, including $D(0,1)=0$, every factor before inversion has zero constant term. For $D=I+2E_{21}$ the first is $q(1+2q)$ and the rest are $q$. Each factor has no reciprocal in the ordinary formal power-series ring. The first $m$ uninverted factors multiply to $q^m(1+2q)$. Their coefficientwise limit is zero, so the infinite product has no reciprocal either. [Conjecture 5.92, printed p. 87, PDF p. 104](https://arxiv.org/pdf/2209.12287v1#page=104) · [Pinned author TeX, lines 4625–4631](https://github.com/maxieds/OnlineBackupsAndStorageCopies/blob/500fb47a69e9f7edc72162689d0ffd8c69e34400/GoogleDrive-maxieds/math-docs-misc/papers/thesis-manuscript-2022.06.21-v2.tex#L4625-L4631).

Reindex the nonzero terms in each column by removing its initial factor of $q$. This gives $\sum_{j\ge0}D(j+k,k)q^j$, with factors $1+2q$ and then $1$ for this kernel. Their product has constant term $1$, and its reciprocal is $C_*(q)=(1+2q)^{-1}=\sum_{k\ge0}(-2)^kq^k$. Here $c_0=1$ and $c_1=-2$, so $C_*$ belongs to both coefficient classes and every row is defined. The first two rows are $1$ and $2/5$. For $n\ge3$, $S_n=(4^{n+1}-4)/3<(4/3)c_n^2$ and $r_n(C_*,D)=2^n/(n\sqrt{S_n})>\sqrt3/(2n)$. The partial sums for this reindexed candidate diverge to $+\infty$, outside the finite-score domain of Question 5.86.

Conjecture 5.95 in §5.3.2 fixes an invertible lower triangular $D$ and sets $M_{D,k}(x)=\sum_{1\le n\le x}D^{-1}(n,k)$ for $1\le k\le x$. Its exponent is

$$
\sqrt{\delta}=\inf\bigl\{\rho>0:\ \max_{1\le k\le x}M_{D,k}(x)=O(x^{\rho+\varepsilon})\ \text{for every }\varepsilon>0\bigr\}.
$$

The conjecture predicts $\rho_C(n)\asymp n^\delta$ as $n\to\infty$, where $\rho_C(n)=\sqrt{S_n}$, for an integer-coefficient $C$ with $C(0)\ne0$ that attains the theoretical maximum of $\mathrm{Corr}(C,D)$. For the kernel here the maximum of the signed column sums is $1$ for $x\ge1$, so $\delta=0$. On the finite-score domain the conjecture’s attainment premise is absent. The unbounded polynomial witnesses also belong to the wider integer-coefficient class with $C(0)\ne0$ used in Conjecture 5.95. [§5.2, definition of $\rho_C$ and discussion after Definition 5.88](https://arxiv.org/pdf/2209.12287v1#page=98) · [§5.3.2, Conjecture 5.95, printed p. 89, PDF p. 106](https://arxiv.org/pdf/2209.12287v1#page=106).

## Triage

The fixed kernel disproves the general existence of finite optimizers under the literal quotient. More generally, for $D_\lambda=I+\lambda E_{21}$ with real $\lambda\ge0$, the second row has numerator $\lambda a+b$ and denominator $2\sqrt{1+\lambda^2}\sqrt{a^2+b^2}$. For $\lambda>1$ the square difference $(\lambda a+b)^2-(a^2+b^2)=(\lambda^2-1)a^2+2\lambda ab$ is strictly positive, and the same quadratics approach the unattained lower endpoint $1+1/(2\sqrt{1+\lambda^2})$. For $0\le\lambda\le1$, the difference $(\lambda a+b)^2-\lambda^2(a^2+b^2)=(1-\lambda^2)b^2+2\lambda ab$ is nonnegative. Then $1+q$ attains the minimum $1+\lambda/(2\sqrt{1+\lambda^2})$. The rows from the third onward give the same unbounded sequence of finite scores throughout this family. This extension and the fixed-degree bound follow from the written argument.

## ASSUMED-UNVERIFIED

The construction concerns the general existence question. Optimization of the specific Lambert divisor kernel in §5.2, the signed objective from Conjecture 5.94, and any extension to arbitrary complex kernels remain outside its scope. An intended convention for undefined rows beyond the printed equation remains undetermined. [Section 5.2](https://arxiv.org/pdf/2209.12287v1#page=98) · [Conjecture 5.94](https://arxiv.org/pdf/2209.12287v1#page=104).

The public candidate already gives the fixed-kernel construction and both witness families. The institutional deposit and the sole arXiv version pose the question and give Schmidt’s product proposal in Conjecture 5.92. Related work by Mousavi and Schmidt, Merca and Schmidt, and Schmidt gives factorization methods, inverse matrices and Lambert-series identities. Schmidt’s later sign-smoothing paper cites the thesis and treats a different Dirichlet-inverse problem. The reviewed sources yielded no separate earlier solution to this precise fixed-kernel endpoint. [Public candidate](https://github.com/the-omega-institute/trureturing/issues/37541) · [arXiv version history](https://arxiv.org/abs/2209.12287) · [Mousavi–Schmidt](https://doi.org/10.1007/s11139-020-00323-5) · [Merca–Schmidt](https://arxiv.org/abs/1712.00611) · [Schmidt’s Lambert-series catalog](https://arxiv.org/abs/2004.02976) · [Sign smoothing](https://arxiv.org/abs/2603.06890).

The bounded search covered the author’s publication list and computational repositories, public issue and pull-request searches, and citation records. OpenAlex reported one citation, confirmed in the sign-smoothing paper, while its reverse listing and Semantic Scholar were rate-limited. OpenCitations returned an empty list, and GitHub did not return a complete source-code search. These limits leave historical priority undetermined. [Author’s research page](https://sites.google.com/view/maxieds/research) · [OpenAlex thesis record](https://openalex.org/W4297435454) · [OpenCitations query](https://api.opencitations.net/index/v2/citations/doi:10.48550/arXiv.2209.12287).
