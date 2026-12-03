---
slug: schmidt-2026-bounded-sign-smoothing-correction
bibkey: schmidt2026magicpartitions
doi: 10.48550/arXiv.2603.06890
url: https://arxiv.org/abs/2603.06890v1
triage: theorem
motivation_gids:
  - D5/S3/Analytic/Dilation/MonsterPrimitiveMobiusRecovery.coeff_dilationSum_eq_powerSubstitutions
---

# An elementary bounded counterexample to Schmidt’s Theorem 1.4(A–B)

## Problem

All arithmetic functions here are real-valued on the positive integers. Their Dirichlet product is $(f*g)(n)=\sum_{d\mid n}f(d)g(n/d)$. Write $\delta_j(n)=\mathbf1_{n=j}$, where $\mathbf1_{E}$ denotes the indicator of $E$. For $f(1)\ne0$, the Dirichlet inverse $g=f^{-1}$ is the unique function with $f*g=g*f=\delta_1$. In particular, $g(1)=1/f(1)$.

Schmidt’s Definition 1.1 gives

$$
P(z)=\prod_{m\ge1}(1+z^m),\qquad q(n)=[z^n]P(z),\qquad
q^*(n)=[z^n]P(z)^{-1}\quad(n\ge0).
$$

These products are defined coefficientwise and converge on $|z|<1$. Both constant coefficients are 1. Definition 1.3, (5a) and (5b), gives

$$
c_1[g](n)=\sum_{j=1}^n g(j)q(n-j),\qquad
c_2[g](n)=\sum_{j=1}^n g(j)q^*(n-j).
$$

For $x\ne0$ the source uses $\operatorname{sgn}(x)=|x|/x$, and at zero it sets $\operatorname{sgn}(0)=+1$. Its Theorem 1.4 assumes $f(n)\ge1$ and prints $f(n)\ll q^*(n)$ as $n\to\infty$. Part (A) asserts $\operatorname{sgn}(c_2[g](n+1))=-\operatorname{sgn}(c_2[g](n))$ eventually, and part (B) asserts that $\operatorname{sgn}(c_1[g](n))$ is eventually constant. We use the magnitude convention $|f(n)|\le C|q^*(n)|$ for all sufficiently large $n$. [Source locator](../Library/Algebra/schmidt2026magicpartitions.md#verified-locator) · [Theorem 1.4](https://arxiv.org/pdf/2603.06890v1#page=3)

## Motivation

The frozen declaration `coeff_dilationSum_eq_powerSubstitutions` identifies weighted power substitutions with a coefficient divisor sum on a primitive ray. On the diagonal ray $(1,1)$, take $F(p,q)=\sum_{n\ge1}a(n)(pq)^n$ with the rational coefficients used below. Give each dilation weight $1$ for odd $m$ and $0$ for even $m$. At $(pq)^N$, the divisor pair $(m,N/m)$ contributes $a(N/m)$ for odd $m$, giving $\sum_{m\mid N,\ m\text{ odd}} a(N/m)$. This is the finite coefficient regrouping in the odd-dilation step. The proof below establishes absolute convergence and the sign oscillation for the exponential sums. [Frozen declaration](https://github.com/the-omega-institute/trureturing/blob/efcec91126e32a8344978bc39e3e9700f690e99f/D5/S3/Analytic/Dilation/MonsterPrimitiveMobiusRecovery.lean#L196-L226)

The bounded correction #37562 registers the distinct input $f(n)=2(1+\mathbf1_{2\mid n})$, with range $\{2,4\}$. The linked written proof uses Mellin continuation and a nonreal zeta zero. The elementary argument below uses the alternate witness from the independent dyadic proof, whose range is $\{2,10\}$. Both settle the same bounded-input correction. [Registration](https://github.com/the-omega-institute/trureturing/issues/37562#issuecomment-7311240942) · [Public analytic proof for the registered input](https://github.com/the-omega-institute/trureturing/issues/37562#issuecomment-7311609876)

## Gap

To contradict both claims on the source’s terms, a single bounded input must satisfy the growth hypothesis and force failures beyond every cutoff, including under the source’s convention at zeros.

## Route

**Theorem.** Take $f(n)=2(1+4\mathbf1_{2\mid n})$ for $n\ge1$. Its exact range is $\{2,10\}$, with $f(1)=2$ and $f(2)=10$. It satisfies $f(n)\le10|q^*(n)|$ for every $n\ge3$. For every cutoff $N$, each of $c_1[f^{-1}](n)$ and $(-1)^n c_2[f^{-1}](n)$ takes both strict signs at indices $n\ge N$.

**Kernels and growth.** Set $R(z)=P(-z)^{-1}$. Separating the odd and even factors and using $(1+z^{2m})^{-1}=(1-z^{2m})/(1-z^{4m})$ gives

$$
R(z)=\prod_{m\text{ odd}}(1-z^m)^{-1}\prod_{m\ge1}\frac{1-z^{2m}}{1-z^{4m}}
=\prod_{m\text{ odd}}(1+z^m).
$$

The cancellations hold coefficientwise and on $|z|<1$, where the products of nonzero factors converge locally uniformly by $\sum_m|z|^m<\infty$. Thus $(-1)^nq^*(n)=|q^*(n)|$ counts partitions into distinct odd parts. A single part works for odd $n$, and $1+(n-1)$ works for even $n\ge4$. This proves the growth bound. It also shows why interpreting the printed bound as $f(n)\le Cq^*(n)$ for positive $C$ would give an empty class of positive inputs.

**Inverse.** Let $\mathbf1$ denote the constant-one arithmetic function and $\mu$ the Möbius function, with $\mu(1)=1$, value zero on nonsquarefree integers, and value $(-1)^r$ on a product of $r$ distinct primes. The identities $\delta_a*\delta_b=\delta_{ab}$ and $\mathbf1*\mu=\delta_1$ give

$$
f=2\mathbf1*(\delta_1+4\delta_2),\qquad
g=\tfrac12\mu*\sum_{k\ge0}(-4)^k\delta_{2^k}.
$$

Indeed the second factor of $f$ cancels the geometric progression on powers of two, and summing $\mu$ over divisors gives zero at $n>1$ by the binomial formula on the distinct primes of $n$. For $m$ odd, the only potentially nonzero contributions to $g(2^km)$ use $\mu(m)$ and, when $k\ge1$, $\mu(2m)=-\mu(m)$. Put $a_0(n)=g(n)$ and $a_1(n)=(-1)^ng(n)$. For either sequence $a$, use

$$
a(2^km)=\mu(m)d_k,\qquad
d_0=\begin{cases}1/2&a=a_0,\\-1/2&a=a_1,\end{cases}\qquad
d_k=\tfrac58(-4)^k\quad(k\ge1).
$$

Consequently $|a(n)|\le n^2$, since $4^k\le(2^km)^2$ and $|\mu(m)|\le1$.

**Odd dilations.** For $t>0$, let $H(t)=\sum_{n\ge1}a(n)e^{-nt}$ and $W(t)=\sum_{m\ge1,\ m\text{ odd}} H(mt)$. The double series is absolutely summable. Its absolute sum is bounded by $\sum_{n\ge1}n^2e^{-nt}/(1-e^{-nt})\le(1-e^{-t})^{-1}\sum_{n\ge1}n^2e^{-nt}$. At index $2^k\ell$ with $\ell$ odd, regrouping gives the coefficient $d_k\sum_{m\mid\ell}\mu(\ell/m)$. Thus

$$
W(t)=\sum_{k\ge0}d_ke^{-2^kt}.
$$

If $\varepsilon H(v)\le M$ on $0<v<\delta$ for $\varepsilon\in\{1,-1\}$ and $M\ge0$, then for $v\ge\delta$ one has $|H(v)|\le C_\delta e^{-v}$, where $C_\delta=\sum_{n\ge1}n^2e^{-(n-1)\delta}<\infty$. There are at most $\delta/t$ positive integers $m$ with $mt<\delta$. The geometric series bounds the other dilations, so

$$
\varepsilon W(t)\le M\delta/t+C_\delta/(e^t-1)\le(M\delta+C_\delta)/t.
$$

**Sampling.** Define $V(t)=\sum_{k\ge0}(-4)^k e^{-2^kt}$ and $t_L=2^{-L}\log 2$ for integers $L\ge1$. The reindexing $j=k-L$ gives

$$
\frac{(-1)^LV(t_L)}{4^L}=\sum_{j=-L}^{\infty}(-4)^j2^{-2^j}\ge\frac1{16}.
$$

In the negative-index sum, starting from $j=-1$ and moving down, the magnitudes decrease because the ratio of successive magnitudes is $2^{2^{j-1}}/4<1$. The first term is $-1/(4\sqrt 2)>-3/16$. Each subsequent positive term paired with the following negative term has nonnegative sum, and an unpaired last term is positive. The terms with $j=0,1,2,3$ give $1/2-1+1-1/4=1/4$. The remaining sum starts positive at $j=4$ and has decreasing magnitudes with ratios $4\,2^{-2^j}\le 4\,2^{-16}$, so it converges absolutely and its sum is nonnegative by pairing. Finally $W(t)=\tfrac58 V(t)+(d_0-\tfrac58)e^{-t}$, whence

$$
(-1)^LW(t_L)\ge\frac5{128}4^L-\frac98.
$$

On the subsequence with $(-1)^L=\varepsilon$, this exceeds the upper bound $(M\delta+C_\delta)2^L/\log 2$ for all sufficiently large $L$. Hence for either $a$, $H$ is unbounded above and below on every interval $(0,\delta)$.

**Transfer to the source signs.** Write $H_i$ for $H$ with coefficients $a_i$ and let $r=e^{-t}$. The absolutely convergent Cauchy products give

$$
\sum_{n\ge1}c_1[g](n)r^n=P(r)H_0(t),\qquad
\sum_{n\ge1}(-1)^nc_2[g](n)r^n=R(r)H_1(t).
$$

The parity factor splits between the input and kernel indices in the second product. Both multipliers are at least 1 for $0<r<1$. The two sums are therefore unbounded above and below near $r=1$. An eventually weakly one-sided coefficient sequence would bound its sum on that side by the bounded polynomial of the finitely many initial terms. Each sequence must therefore have both strict signs beyond every cutoff.

The strict signs rule out part (B) directly. For part (A), eventual alternation would make $(-1)^n\operatorname{sgn}(c_2[g](n))$ constant there. At every nonzero coefficient this expression is the strict sign of $(-1)^nc_2[g](n)$. Zero coefficients do not affect the contradiction.

## Falsifier

Given any cutoff, the two strict signs in $c_1[g]$ contradict constancy in (B). The two strict signs of the parity-twisted sequence contradict alternation of the literal untwisted $c_2[g]$ in (A). Both contradictions use the same bounded positive input.

## Evidence

The proof uses the factorization of the reciprocal kernel, the Möbius divisor sum and the explicit alternating sample bound. The analytic proof for the distinct registered input provides a second witness for the same correction. [Registered proof](https://github.com/the-omega-institute/trureturing/issues/37562#issuecomment-7311609876)

## Triage

This result is a correction to the statement labeled Theorem 1.4 in v1. One bounded positive input suffices for both parts. Odd dilation isolates the powers of two and the resulting samples grow faster than permitted by either one-sided Abel bound. The argument proves cofinal strict signs and leaves the sizes and locations of individual coefficient witnesses unquantified.

## ASSUMED-UNVERIFIED

Priority beyond the works inspected in the linked proof is undetermined. The correction concerns parts (A) and (B) under the stated magnitude convention. [Scope of the literature check](https://github.com/the-omega-institute/trureturing/issues/37562#issuecomment-7311609876)
