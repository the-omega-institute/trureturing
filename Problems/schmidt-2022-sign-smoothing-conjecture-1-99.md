---
slug: schmidt-2022-sign-smoothing-conjecture-1-99
bibkey: schmidt2022factorization
doi: 10.48550/arXiv.2209.12287
url: https://arxiv.org/abs/2209.12287v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Partitions/OrdinaryEulerProduct
  - D5/S3/Factorization/Combinatorics/StrictDivisorChainMobius
---

# Completely multiplicative counterexamples to Schmidt’s Conjecture 1.99

## Problem

In Appendix A.1 of his Georgia Tech dissertation, Maxie Dion Schmidt asks whether two partition transforms of Dirichlet inverses eventually have constant sign. The source is arXiv:2209.12287v1, submitted 25 September 2022. The institutional deposit reproduces the same statement. [Bibliographic note and verified locator](../Library/Algebra/schmidt2022factorization.md#verified-locator) · [Definitions 1.96–1.98 and (C.1)–(C.3), printed p. 90, PDF p. 107](https://arxiv.org/pdf/2209.12287v1#page=107) · [(C.4), printed p. 91, PDF p. 108](https://arxiv.org/pdf/2209.12287v1#page=108)

In $\mathbb Z[[x]]$, define
$$
p_1(n)=[x^n]\prod_{m\ge1}(1+x^m),\qquad
p_2(n)=[x^n]\prod_{m\ge1}(1+x^m)^{-1}\qquad(n\ge0).
$$
The reciprocal factors have expansions $\sum_{a\ge0}(-1)^a x^{ma}$. In either product the coefficient of $x^n$ depends only on the factors with $m\le n$, and $p_1(0)=p_2(0)=1$. For an arithmetic function $g$ on the positive integers, put
$$
U_i[g](n)=\sum_{j=1}^n g(j)p_i(n-j),\qquad
s_1[g](n)=U_1[g](n),\qquad s_2[g](n)=(-1)^n U_2[g](n).
$$
The sums at $n=0$ are empty. For each $i$, Definition 1.98 sets
$$
M_i[g]=\sup\{N\ge1:\ \operatorname{sgn}(s_i[g](n))\text{ fails to be constant for }n\ge N\}.
$$

Conjecture 1.99 assumes a nonconstant Dirichlet-invertible input $f$ and imposes no upper growth bound. Clauses (C.1) and (C.2) assert boundedness of $M_1[f^{-1}]$ and $M_2[f^{-1}]$ for constant-sign $f$. Clauses (C.3) and (C.4) assert the respective bounds when $f$ takes both strict signs. Each clause also says the eventual sign “is given by” the corresponding printed equation.

| Clause | Printed equation |
| --- | --- |
| (C.1) | $\operatorname{sgn}(f(M_1[f^{-1}]))=-\operatorname{sgn}(f(1))$ |
| (C.2) | $\operatorname{sgn}(f(M_2[f^{-1}]))=\operatorname{sgn}(f(1))$ |
| (C.3) | $\operatorname{sgn}(f(M_1[f^{-1}]))=\operatorname{sgn}(f(1))$ |
| (C.4) | $\operatorname{sgn}(f(M_2[f^{-1}]))=-\operatorname{sgn}(f(1))$ |

For $f(1)=1$, the right-hand sides are $-,+,+,-$. In (C.1), if $f$ is positive and $M_1[f^{-1}]$ is a positive integer, the literal left-hand side is positive while the right-hand side is negative. Definition 1.98 also supplies no positive integer argument of $f$ when the set of failed cutoffs is empty. The argument below addresses the boundedness conjunct of every clause and requires no interpretation of these sign equations.

## Motivation

The frozen ordinary Euler-product module identifies the usual partition series with the reciprocal Euler product. Schmidt uses the distinct-part series and its reciprocal, and both have unit constant term. The frozen strict-divisor-chain module gives another occurrence of the Möbius factor that enters the Dirichlet inverse. In this problem those two structures meet in a finite coefficient sum whose diagonal term has coefficient one. [Ordinary Euler product](../D5/S3/Combinatorics/Partitions/OrdinaryEulerProduct.lean) · [Strict divisor chains and Möbius values](../D5/S3/Factorization/Combinatorics/StrictDivisorChainMobius.lean)

## Gap

For a refutation of the boundedness claims, each transform must exhibit both strict signs beyond every cutoff for a single final input of the required type. A large prime weight can dominate a finite row. To pass from finite rows to the original claim, the weights have to force opposite signs in both transforms for both input types and preserve all the inequalities under later assignments.

## Route

**Theorem.** There exist nowhere-zero completely multiplicative functions $f_+,f_-:\mathbb Z_{>0}\to\mathbb Z$ with $f_+(1)=f_-(1)=1$. The function $f_+$ is positive and nonconstant, and $f_-$ takes both signs. There are odd primes $p_r<q_r$ for all $r\ge1$, with $p_rq_r<p_{r+1}$, such that for each $\sigma\in\{+,-\}$,
$$
\begin{aligned}
s_1[f_\sigma^{-1}](p_r)&<-r, & s_1[f_\sigma^{-1}](p_rq_r)&>r,\\
s_2[f_\sigma^{-1}](p_r)&>r, & s_2[f_\sigma^{-1}](p_rq_r)&<-r.
\end{aligned}
$$

### Dirichlet inversion from prime weights

For any assignment of nonzero integers $w(\ell)$ to primes, set $f(n)=\prod_{\ell\mid n} w(\ell)^{v_\ell(n)}$, with the product over prime divisors. The empty product is one and the exponents add under multiplication, so $f$ is normalized, nowhere zero, and completely multiplicative.

Define $\mu(n)=0$ if a prime square divides $n$ and $\mu(n)=(-1)^k$ if $n$ is a product of $k$ distinct primes, including $\mu(1)=1$. With $g=\mu f$ denoting pointwise multiplication, Dirichlet convolution gives
$$
(f*g)(n)=\sum_{d\mid n} f(d)\mu(n/d) f(n/d)
        =f(n)\sum_{e\mid n}\mu(e).
$$
The sum at $n=1$ equals one. At $n>1$ the nonzero contributions correspond to subsets of the nonempty set of prime divisors of $n$. Pairing subsets that differ at one fixed prime cancels the two terms of each pair. Thus $f*g$ is the convolution identity. Commutativity and associativity follow from finite sums over factorizations, so $g=f^{-1}$.

### Forcing two rows with one weight

For a fixed finite assignment of prime weights, extend temporarily by weight one and call the resulting function $f_0$. Choose distinct odd primes $p<q$ larger than every prime already assigned. Change their two weights to a common positive integer $T$ to obtain $f_T$ and put $g_T=\mu f_T$. For every positive integer $j$,
$$
g_T(j)=\mu(j)f_0(j)T^{\mathbf 1_{p\mid j}+\mathbf 1_{q\mid j}}.
$$
For squarefree $j$ the formula follows by multiplying the assigned weights. Both sides vanish at nonsquarefree $j$.

At $n=p$, the terms with $j<p$ have no new prime divisor and the term with $j=p$ is $-T$ in each $U_i$. At $n=pq$, the only positive $j\le pq$ divisible by both distinct primes is $pq$ itself. Its term in each $U_i$ is $T^2$. The other terms have degree at most one in $T$. Explicitly,
$$
\begin{aligned}
U_i[g_T](p)&=A_i-T,\\
U_i[g_T](pq)&=T^2+B_iT+C_i,\\
A_i&=\sum_{1\le j<p}\mu(j)f_0(j)p_i(p-j),\\
B_i&=\sum_{\substack{1\le j<pq\\p\mid j\ \text{or}\ q\mid j}}\mu(j)f_0(j)p_i(pq-j),\\
C_i&=\sum_{\substack{1\le j<pq\\p\nmid j,\ q\nmid j}}\mu(j)f_0(j)p_i(pq-j).
\end{aligned}
$$
For an integer $H\ge0$, take
$$
T\ \ge\ 2+H+\sum_{i=1}^{2}\bigl(|A_i|+|B_i|+|C_i|\bigr).
$$
For each $i$ this gives $A_i-T<-H$, $T+B_i\ge1$, and $T+C_i>H$. Since $T>0$, the quadratic is $T(T+B_i)+C_i\ge T+C_i>H$. Both endpoints are odd, so the exterior factor $(-1)^n$ reverses the signs for $s_2$. The two raw rows for each kernel therefore give

| Transform | At $p$ | At $pq$ |
| --- | --- | --- |
| $s_1[g_T]$ | $<-H$ | $>H$ |
| $s_2[g_T]$ | $>H$ | $<-H$ |

### Simultaneous infinite assignment

Start with $R_0=2$ and weights $w_+(2)=1$ and $w_-(2)=-1$. For $r\ge1$, take the least prime $p_r>R_{r-1}$ and the least prime $q_r>p_r$, and put $R_r=p_rq_r$. Infinitude of the primes ensures both exist, and both are odd. Use $H=r$ in the displayed bound for each of the two previous assignments, temporarily using weight one at every unspecified prime. Let $T_r$ be the maximum of the two integer bounds and $2^{p_r^2}$. Assign $T_r$ at both new primes in both assignments. After all stages every prime left unassigned has weight one.

These prime weights define two functions on every positive integer by finite factorization. All primes assigned at stages after $r$ exceed $R_r$ and divide none of $1,\ldots,R_r$. Consequently the final inverse coefficients $\mu(j)f_\sigma(j)$ agree on that entire range with the coefficients used at stage $r$. Both transforms at $p_r$ and $R_r$ use only this range. This proves the four displayed inequalities for each final function and at the same indices. Positivity of $f_+$ follows from its weights and $f_+(p_1)=T_1>1$. For $f_-$ the values at $1$ and $2$ are $1$ and $-1$. In fact $f_-(n)=(-1)^{v_2(n)} f_+(n)$.

### Range of the construction

The bounds give divergence in absolute value along both selected subsequences for each transform of each witness. The extra term in the choice of $T_r$ also gives $|f_\sigma(p_r)|=|f_\sigma^{-1}(p_r)|\ge2^{p_r^2}$. Along these primes their absolute values outgrow every fixed polynomial and every fixed multiple of $|p_2(p_r)|$. Indeed, each partition contributes an integer of absolute value one in the expansion of the reciprocal product, and the number of partitions of $n\ge1$ is at most the $2^{n-1}$ compositions of $n$, obtained by placing breaks among $n$ ones. These are subsequence bounds.

The same row argument works for any finite family of real lower triangular arrays $K(n,j)$ with positive diagonal. The leading coefficients of the unmodified row sums are $-K(p,p)$ at $p$ and $K(pq,pq)$ at $pq$. A common integer $T$ forces the strict inequalities with any prescribed finite margin because there are finitely many polynomials at each stage. The stage rule preserves any prescribed finite assignment of nonzero integer prime weights by starting beyond its largest prime.

## Falsifier

For every integer cutoff $N$ and every finite magnitude bound, strict increase gives a stage with $N<p_r<p_rq_r$ and $r$ above the bound. At these two indices each transform takes opposite nonzero signs with magnitudes exceeding the bound. Thus each set defining $M_i[f_\sigma^{-1}]$ contains every positive integer and is unbounded. This refutes the boundedness conjunct in (C.1) and (C.2) for $f_+$ and in (C.3) and (C.4) for $f_-$, independently of the printed sign equations and of any convention for the sign at zero.

## Evidence

The written proof uses only formal integer coefficients of finite rows, the Möbius divisor identity, and the preservation of each finite range by the subsequent prime assignments. An independent finite-coefficient check used distinct-part counting, the recurrence for the reciprocal series, and the divisor recurrence for the inverse. For the first prime pair $(p,q)=(3,5)$ and the admissible weight $T=105$ with margin $H=1$, it gives the following values at the first two odd endpoints. The weight here illustrates the finite row argument before the additional $2^{p_r^2}$ bound is imposed. [Public proof](https://github.com/the-omega-institute/trureturing/issues/37540#issuecomment-7311008585)

| $f(2)$ | $s_1(3)$ | $s_1(15)$ | $s_2(3)$ | $s_2(15)$ |
| ---: | ---: | ---: | ---: | ---: |
| $1$ | $-105$ | $9551$ | $104$ | $-10187$ |
| $-1$ | $-103$ | $7275$ | $106$ | $-10813$ |

Schmidt's follow-up *Magic partition functions: Sign smoothing convolutions with Dirichlet invertible arithmetic functions*, arXiv:2603.06890v1, 6 March 2026, writes $c_1=s_1$ and $s_2[g](n)=(-1)^n c_2[g](n)$. Theorem 1.4(A) states eventual sign alternation of $c_2[f^{-1}]$, and part (B) states eventual constancy of the sign of $c_1[f^{-1}]$. Its assumptions are $f(n)\ge1$ for all $n$ and the growth condition printed as $f(n)\ll q^*(n)$ as $n\to\infty$, with $q^*=p_2$. It assigns sign $+1$ at zero. On a nonzero tail, the alternation in (A) corresponds to constant sign for the parity-twisted transform. [Definition 1.3 and Theorem 1.4](https://arxiv.org/pdf/2603.06890v1#page=3)

In §2, the proof offered for (A) asserts $f^{-1}(n+1)=o(c_2[f^{-1}](n))$ without deriving it from the printed growth condition on $f$. For (B), §2 gives a sentence invoking a similar argument with the positive kernel $q(n)$. The note following Table A.4 reports failure of (A) for the fast-growing double factorial. The table shows a finite failure of alternation, including two negative entries at $n=2,3$. Its six rows give no evidence of violations arbitrarily far out. [§2](https://arxiv.org/pdf/2603.06890v1#page=4) · [Table A.4 and note](https://arxiv.org/pdf/2603.06890v1#page=7)

## Triage

The simultaneous refutation on the unrestricted thesis domain uses completely multiplicative integer inputs of the two sign types. The public written proof establishes the cofinal strict signs, the shared prime sequence and the quantitative subsequence bounds. [Public written proof](https://github.com/the-omega-institute/trureturing/issues/37540#issuecomment-7311008585) · [Public settlement](https://github.com/the-omega-institute/trureturing/issues/37540#issuecomment-7311009530)

## ASSUMED-UNVERIFIED

The restricted 2026 theorem is outside the conclusion. The positive example exceeds the magnitude of its growth bound along the prime subsequence, and the mixed-sign example falls outside positivity as well. Oscillation is existential. For instance, the completely multiplicative Liouville function $\lambda(n)=(-1)^{\sum_\ell v_\ell(n)}$ takes both signs but has $\lambda^{-1}=\mu^2$. Its first transform is strictly positive at every $n\ge1$ because all its summands are nonnegative and the $j=1$ term is $p_1(n-1)>0$. For $n>1$ this follows from the one-part partition of $n-1$, and at $n=1$ it follows from $p_1(0)=1$.

The checked works yielded no earlier construction of the simultaneous two-witness result. The source review covered Schmidt's follow-up and related work on Möbius and Lambert-series identities and growth of Dirichlet inverses. It consulted arXiv, the OpenAlex work records, DataCite, Crossref, GitHub, and MathOverflow. OpenAlex did not return its reverse-citation list and Semantic Scholar returned HTTP 429. zbMATH timed out and its public search returned HTTP 403. Google Scholar presented a verification page. Priority beyond the inspected record remains undetermined. [Mousavi–Schmidt](https://arxiv.org/abs/1810.08373v3) · [Merca–Schmidt on Lambert series](https://arxiv.org/abs/1712.00611v1) · [Merca–Schmidt on Möbius partition identities](https://arxiv.org/abs/2310.13658v1) · [Baustian–Bobkov on inverse growth](https://arxiv.org/abs/1903.12445) · [OpenAlex thesis record](https://openalex.org/W4297435454)
