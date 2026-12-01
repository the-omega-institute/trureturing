---
slug: schmidt-2022-correlation-extrema-question-5-86
bibkey: schmidt2022factorization
doi: 10.48550/arXiv.2209.12287
url: https://arxiv.org/abs/2209.12287v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/GoldenResource/HarmonicGammaTail
---

# A fixed kernel with neither finite extremum in Schmidt’s Question 5.86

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

All rows are nonnegative. For a polynomial with $c_1\ne0$, every row after its degree has zero numerator and a positive denominator.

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

Consequently $R(P_N,D)>(\sqrt3/2)\sum_{n=3}^N1/n$. Every complete block $2^m\le n<2^{m+1}$ with $m\ge2$ contributes at least $1/2$ to the harmonic sum. These finite polynomial scores are unbounded above, so neither class has a maximum. Both witness families have nonnegative coefficients. With a fixed degree ceiling $N\ge1$, Cauchy–Schwarz instead bounds $R(C,D)$ above by $\sum_{n=1}^N1/n$ since each defined row is at most $1/n$.

## Falsifier

A series in either stated class with $c_1\ne0$ and a finite total at or below $L$ would falsify the strict lower bound. A uniform upper bound across the scores of $P_N$ would falsify the upper witness argument. The infimum also depends on using the printed domain. If one assigns zero to every undefined prefix row, the constant $C(q)=1$ attains $0$ in both coefficient classes. Excluding constants from that extension still gives infimum $0$ since $1+q^N$ for $N\ge3$ has a sole positive contribution $1/N$. Every nonconstant has a positive contribution at its first nonzero positive-index coefficient because $A(n,n)=1$. Including $c_0^2$ in $S_n$ also gives $C(q)=1$ score $0$. Finite scores stay unbounded under both modifications. The original geometric witnesses apply unchanged for the zero assignment, and their modified energy with $c_0^2$ included is at most $2c_n^2$ for $3\le n\le N$.

## Evidence

Equation (1) specifies no value for a zero prefix norm. Example 5.87 uses a $c_0$-inclusive norm in a Lambert-series display, and its piecewise zero applies outside $1\le k\le n\le N$. Section 5.2 returns to a positive-index norm and includes a finite numerical entry for $C_{5,1}$, whose first positive exponent is $2$. Listing A.3 likewise uses the finite visualization routine on $(q^2;q^5)_\infty$, which has $c_1=0$. [Example 5.87](https://arxiv.org/pdf/2209.12287v1#page=97) · [Section 5.2](https://arxiv.org/pdf/2209.12287v1#page=98) · [Figure 5.2](https://arxiv.org/pdf/2209.12287v1#page=100) · [Listing A.3](https://arxiv.org/pdf/2209.12287v1#page=118).

The visualization routine in Listing A.2 and the deposited Mathematica source explicitly returns zero when $S_n=0$. For $S_n>0$ the code divides each entry by $n\sqrt{W_n/\sqrt{S_n}}$. For $C=1+4q$, its first row is $8$, whereas equation (1) gives $1$. The routine therefore implements a distinct normalization even on positive prefixes. The Georgia Tech deposit and the pinned arXiv edition agree at the cited equation, question, example and listing. [Listing A.2, lines 104–126](https://arxiv.org/pdf/2209.12287v1#page=115) · [Deposited Mathematica package](https://repository.gatech.edu/server/api/core/bitstreams/228aefb8-fded-4fdb-b596-21e259e39d4e/content) · [Georgia Tech dissertation](https://hdl.handle.net/1853/67248).

A scratch Lean 4.35.0 theorem, `SchmidtCorr.question_5_86_original`, checks the two classes of actual formal power series, the inverse of every leading block, the one-based row quotient with a nonzero-denominator hypothesis, and the finite score as a real limit of partial sums. It establishes the endpoint, its nonattainment and upper unboundedness using both polynomial families. Its reported axiom closure is `propext`, `Classical.choice`, and `Quot.sound`. The theorem remains a scratch result outside the frozen library. [Reviewed proof](https://github.com/the-omega-institute/trureturing/issues/37541#issuecomment-7311195407) · [Registered settlement](https://github.com/the-omega-institute/trureturing/issues/37541#issuecomment-7311196211).

## Triage

The fixed kernel disproves the general existence of finite optimizers under the literal quotient. More generally, for $D_\lambda=I+\lambda E_{21}$ with real $\lambda\ge0$, the second row has numerator $\lambda a+b$ and denominator $2\sqrt{1+\lambda^2}\sqrt{a^2+b^2}$. For $\lambda>1$ the square difference $(\lambda a+b)^2-(a^2+b^2)=(\lambda^2-1)a^2+2\lambda ab$ is strictly positive, and the same quadratics approach the unattained lower endpoint $1+1/(2\sqrt{1+\lambda^2})$. For $0\le\lambda\le1$, the difference $(\lambda a+b)^2-\lambda^2(a^2+b^2)=(1-\lambda^2)b^2+2\lambda ab$ is nonnegative. Then $1+q$ attains the minimum $1+\lambda/(2\sqrt{1+\lambda^2})$. The rows from the third onward give the same unbounded sequence of finite scores throughout this family. This extension and the fixed-degree bound follow from the written argument.

## ASSUMED-UNVERIFIED

The construction concerns the general existence question. Optimization of the specific Lambert divisor kernel in §5.2, the signed objective from Conjecture 5.94, and any extension to arbitrary complex kernels remain outside its scope. An intended convention for undefined rows beyond the printed equation remains undetermined. [Section 5.2](https://arxiv.org/pdf/2209.12287v1#page=98) · [Conjecture 5.94](https://arxiv.org/pdf/2209.12287v1#page=104).

The public candidate already gives the fixed-kernel construction and both witness families. The institutional deposit and the sole arXiv version pose the question. Related work by Mousavi and Schmidt, Merca and Schmidt, and Schmidt gives factorization methods, inverse matrices and Lambert-series identities. Schmidt’s later sign-smoothing paper cites the thesis and treats a different Dirichlet-inverse problem. The reviewed sources yielded no separate earlier solution to this precise fixed-kernel endpoint. [Public candidate](https://github.com/the-omega-institute/trureturing/issues/37541) · [arXiv version history](https://arxiv.org/abs/2209.12287) · [Mousavi–Schmidt](https://doi.org/10.1007/s11139-020-00323-5) · [Merca–Schmidt](https://arxiv.org/abs/1712.00611) · [Schmidt’s Lambert-series catalog](https://arxiv.org/abs/2004.02976) · [Sign smoothing](https://arxiv.org/abs/2603.06890).

The bounded search covered the author’s publication list and computational repositories, public issue and pull-request searches, and citation records. OpenAlex reported one citation, confirmed in the sign-smoothing paper, while its reverse listing and Semantic Scholar were rate-limited. OpenCitations returned an empty list, and GitHub did not return a complete source-code search. These limits leave historical priority undetermined. [Author’s research page](https://sites.google.com/view/maxieds/research) · [OpenAlex thesis record](https://openalex.org/W4297435454) · [OpenCitations query](https://api.opencitations.net/index/v2/citations/doi:10.48550/arXiv.2209.12287).
