---
slug: hetyei-2010-flat-bernoulli-cutoff
bibkey: hetyei2010stronglybernoulli
doi: 10.1016/j.jcta.2010.01.003
url: https://arxiv.org/abs/0912.0573v1
triage: theorem
motivation_gids:
  - D5/S3/Constants/Moments/CatalanSquareHankelGrowth
---

# Hetyei’s Conjecture 6.10

## Problem

In the flat Bernoulli truncation game, $n\kappa_{n-1}>\kappa_n$ for every integer $n\ge12$. At $n=11$ the reverse strict inequality holds, with $`\kappa_{11}-11\kappa_{10}=105\,072`$. Thus 12 is the least cutoff from which the inequality holds at every rank. The inequality holds at every positive even rank ($n\ge2$) and every odd rank at least 13. It reverses at ranks 3, 5, 7, 9 and 11, and is an equality at rank 1. [Hetyei, arXiv:0912.0573v1, §6, pp. 17–20](https://arxiv.org/pdf/0912.0573v1#page=17) · [Journal article](https://doi.org/10.1016/j.jcta.2010.01.003)
## Motivation

The game asks when the number of words whose last-letter deletion leads to a losing position exceeds the total number of losing words at that rank. The comparison reduces to competition between one pole and a sequence of positive moments. The frozen Catalan moment module provides a related example of realizing coefficients as moments and using positivity of their Hankel matrices. [Catalan moment construction](../D5/S3/Constants/Moments/CatalanSquareHankelGrowth.lean)

## Gap

Hetyei gives the generating functions and observes the finite sign change. The integral form printed in arXiv v1 has the opposite sign in equation (23). The known asymptotic sign and the finite coefficient table leave the sharp all-rank cutoff to be established. [Source and prior results](../Library/PermutationPatterns/hetyei2010stronglybernoulli.md)

## Route

### The original words and their coefficients

At rank $n$ a word has letters $1\le u_i\le i$. A move to its prefix of length $m$, $1\le m<n$, is legal exactly when $u_{m+1}<u_j$ for every $m+1<j\le n$. The strict inequalities are vacuous when $m=n-1$. The empty word is terminal and cannot be reached from a positive rank. Play strictly decreases rank, so the normal-play losing words are the kernel positions. These rules and the conjecture are Hetyei’s. The generating function recovered below appears as his equation (15), attributed there to [4, Proposition 7.3]. [Hetyei, §6, Lemma 6.1 and eq. (15)](https://arxiv.org/pdf/0912.0573v1#page=17) · [Hetyei, *Enumeration by Kernel Positions*, 2009](https://doi.org/10.1016/j.aam.2008.11.001)

Every winning word has a reachable losing prefix by the recursive definition of winning. Suppose two such prefixes have lengths $m<k$. The condition for cutting the original word to $m$ restricts to the shorter set of indices $m+1<j\le k$, so the prefix of length $k$ can move to the prefix of length $m$, contradicting that both are losing. Each winning word therefore contributes exactly once to the count by reachable losing prefix.

For a fixed prefix of length $m$ and fixed $v=u_{m+1}$, the independent choices at position $j>m+1$ number $j-v$. Put $r=n-m-1$ and $\ell=m+1-v$. The number of extensions of rank $n$ which can move to the prefix is

```math
 \sum_{v=1}^{m+1}\prod_{j=m+2}^n(j-v)
 =r!\sum_{\ell=0}^m\binom{r+\ell}{r}
 =r!\binom{n}{m}
 =\frac{n!}{m!(n-m)}.
```

The formula includes $r=0$ with an empty product. Since there are $n!$ words of rank $n$, for every $n\ge1$ the losing count satisfies

```math
 1=\frac{\kappa_n}{n!}
      +\sum_{m=1}^{n-1}\frac{\kappa_m}{m!}\frac{1}{n-m}.
```

Define $H(z)=\sum_{n\ge1}\kappa_n z^n/n!$ and $F(z)=1/(1-\log(1-z))=\sum_{j\ge0}c_jz^j$. The series for $H$ converges on $|z|<1$ since $0\le\kappa_n\le n!$. On this disk the convolution gives $H(z)(1-\log(1-z))=z/(1-z)$, hence $F(z)=(1-z)H(z)/z$. In particular $c_0=1$, and for $j\ge1$,

```math
 (j+1)!\,c_j=\kappa_{j+1}-(j+1)\kappa_j=j!(K_j-jK_{j-1}),
 \qquad K_j=\frac{\kappa_{j+1}}{j+1}.
```

Consequently the game claim at rank $n\ge2$ is $c_{n-1}<0$. Its printed equivalent $jK_{j-1}>K_j$ starts at $j=11$. It follows by setting $n=j+1$ and dividing by $j+1$. [Hetyei, eqs. (15)–(17), Lemma 6.9 and Conjecture 6.10](https://arxiv.org/pdf/0912.0573v1#page=18)

The permutations counted by $K_j$ are the §6.8 class. Each consecutive block has length at least two, ends in its smallest value, and starts with its second smallest. The end of each block is forced by the first subsequent value smaller than the first value of the block, so block decompositions are unique. A block on a prescribed $b$-element set has $(b-2)!$ orders. The ordered list of blocks has exponential generating function $1/(1-\sum_{b\ge2}(b-2)!z^b/b!)=1/((1-z)(1-\log(1-z)))$, independently confirming the $K_j$ correspondence. The paper’s connected or indecomposable permutations in §4, sequence A003319, count kernel positions of the instant Bernoulli game. Their first two positive-rank counts are $1,1$, while $K_1,K_2$ are $0,1$. [Hetyei, §4, Lemma 4.6 and §6, Corollary 6.8](https://arxiv.org/pdf/0912.0573v1#page=10) · [A003319](https://oeis.org/A003319) · [A089064](https://oeis.org/A089064)

### Hetyei’s falling-factorial integral

For $|z|<1$, $`F(z)=\int_0^\infty e^{-x}(1-z)^x\,dx`$, with the principal logarithm used for the power. On $|z|\le r<1$ the integrand is bounded in modulus by $((1+r)/e)^x$, so Cauchy coefficient extraction commutes with the integral. With $x^{\underline{j}}=x(x-1)\cdots(x-j+1)$, this gives

```math
 j!c_j=(-1)^j\int_0^\infty x^{\underline{j}}e^{-x}\,dx.
```

Hetyei’s $a_j$ is the integral itself, or $(-1)^j j!c_j$, as in his equations (21) and (22). By the coefficient bridge, the equivalent of Conjecture 6.10 is

```math
(-1)^j\int_0^\infty x^{\underline{j}}e^{-x}\,dx<0
\qquad (j\ge11).
```

The $>0$ in equation (23) of arXiv v1 is a sign error. [Hetyei, eqs. (21)–(23), pp. 19–20](https://arxiv.org/pdf/0912.0573v1#page=19)

### The reciprocal-logarithm pole and cut

Feng Qi’s equation (4.10), citing Lemma 2.1 (2.2) of Feng Qi and Xiao-Jing Zhang, gives on $A=\mathbb C\setminus(-\infty,0]$

```math
 \frac1{\operatorname{Log}(1+w)}
 =\frac1w+\int_1^\infty
   \frac{dt}{((\log(t-1))^2+\pi^2)(w+t)}.
```

Qi and Zhang’s Remark 5.2 identifies the missing $1/w$ in the earlier Berg–Pedersen formula. In the identity above set $w=(1-z)/e-1$ and $x=1+e(t-1)$, so $w+t=(x-z)/e$ and $dt=dx/e$. The logarithm on the left is $\operatorname{Log}(1-z)-1$. Thus with $\rho=e-1$ and $d(x)=1/((\log(x-1)-1)^2+\pi^2)$ for $x>1$, one obtains

```math
 F(z)=\frac{e}{z+\rho}-\int_1^\infty\frac{d(x)}{x-z}\,dx .
```

The substitution applies directly for real $z<-\rho$, where $w>0$. The displayed right-hand side extends holomorphically off the cut and the pole, and the identity theorem continues the equality to $`\mathbb C\setminus([1,\infty)\cup\{-\rho\})`$, which contains $|z|<1$. [Qi, eq. (4.10)](https://arxiv.org/pdf/1301.6845v1) · [Qi and Zhang, Lemma 2.1 and Remark 5.2](https://arxiv.org/pdf/1301.6425v2) · [Berg and Pedersen, preprint eq. (33)](https://arxiv.org/pdf/0912.2185#page=12) · [Berg–Pedersen paper record](https://arxiv.org/abs/0912.2185)

The positive cut density and its subtraction can also be checked directly. The denominator $1-\operatorname{Log}(1-z)$ has derivative $1/(1-z)$, so the pole at $-\rho$ has residue $e$. At $x>1$, $\operatorname{Log}(1-(x\pm i0))=\log(x-1)\mp i\pi$, giving $`F(x+i0)-F(x-i0)=-2\pi i\,d(x)`$. To recover the integral by Cauchy’s formula, subtract $e/(z+\rho)$ and integrate the resulting holomorphic function divided by $\zeta-z$, where $\zeta$ is the integration variable on a slit annulus centered at 1. The upper edge runs from left to right. The lower edge runs in the opposite direction. The inner circular contribution vanishes since $F=O(1/|\log|1-z||)$ there and the subtracted pole term is bounded. The outer circular contribution is $O(1/\log R)$ for radius $R$, since the kernel contributes $O(1/R)$. The two edges give the jump integral shown above. Its absolute convergence follows from $0<d(x)\le1/\pi^2$ near $1$ and $d(x)=O((\log x)^{-2})$ at infinity. The same bounds give locally uniform domination of the Cauchy transform off its cut.

For every $|z|\le r<1$, the integrated absolute geometric series is bounded by $d(x)/(x-r)\le d(x)/((1-r)x)$. Since $\rho>1$, expanding both terms gives for all $j\ge0$

```math
 c_j=\frac{e(-1)^j}{\rho^{j+1}}-I_j,
 \qquad I_j=\int_1^\infty \frac{d(x)}{x^{j+1}}\,dx>0.
```

Every odd $j$ gives $c_j<0$.

### The exact crossing and the all-rank bound

The identity $(1+\sum_{k\ge1}z^k/k)F(z)=1$ gives $c_j=-\sum_{k=1}^j c_{j-k}/k$ for $j\ge1$. For $D_j=j!c_j$ the recurrence becomes $D_0=1$ and $D_j=-\sum_{k=1}^j (j!/((j-k)!k))D_{j-k}$, with integer multipliers $\binom{j}{k}(k-1)!$. Evaluating it gives $10!c_{10}=9552$ and $12!c_{12}=-519312$. An independent integer calculation multiplies the falling-factorial polynomial successively by $x-i$ and replaces each $x^k$ by $k!$ in its integral. Both values agree with the last column of Weniger’s Table 1, which gives $(-1)^j\sum_k s(j,k)k!=j!c_j$ for signed first-kind Stirling numbers. Applying the game recurrence gives $\kappa_{10}=813840$ and $\kappa_{11}=9057312$. The reversal is $`11!\,c_{10}=11\cdot9552=105072`$. [Weniger, §6, eq. (6.4) and Table 1](https://arxiv.org/pdf/1005.0466v1#page=7)

Set $B_m=\rho^{2m+1}I_{2m}$. Then $`B_m=\int Y(x)^m\,d\mu(x)`$, with $Y(x)=(\rho/x)^2$ and $`d\mu(x)=\rho\,d(x)\,dx/x`$. The measure is finite and positive and $Y$ is bounded. Cauchy–Schwarz applied to $Y^{m/2}$ and $Y^{(m+2)/2}$ gives $B_{m+1}^2\le B_mB_{m+2}$ for every $m\ge0$, with strictness since proportionality would force $Y$ to be constant almost everywhere for $\mu$, whose density is positive on $(1,\infty)$. Positivity gives nondecreasing ratios $B_{m+1}/B_m$. Since $\rho^{2m+1}c_{2m}=e-B_m$, the exact coefficient values imply $0<B_5<e<B_6$. For every $m\ge5$, $B_{m+1}/B_m\ge B_6/B_5>1$. Hence $B_m\ge B_6>e$ for every $m\ge6$, so $c_{2m}<0$ there. Together with the odd coefficients this proves $c_j<0$ for every $j\ge11$.

For completeness $j!c_j$ at $j=2,4,6,8,10$ is respectively $1,4,38,600,9552$. On game ranks $n\ge2$, the inequality holds at every even rank and every odd rank at least 13. It reverses at $3,5,7,9,11$. At rank 1, counting the empty position as Hetyei’s terminal rank-0 word gives $\kappa_0=\kappa_1=1$, so there is equality. The rank-0 count does not enter the positive-rank convolution because no move reaches it.


## Falsifier

Any word counted twice among legal moves to losing prefixes would invalidate the convolution. A coefficient of nonnegative sign at an index $j\ge11$ would refute the claimed inequality. The positive coefficient at $j=10$ gives the strict rank-11 reversal.

## Evidence

The game-to-series count and the analytic identities are proved above. The source review’s Lean checks cover the exact finite falling-factorial values, restriction of the local move condition to a shorter prefix, and sign propagation given the coefficient identity and positive log-convex moments. [Issue #37427](https://github.com/the-omega-institute/trureturing/issues/37427) · [Posted source proof](https://github.com/the-omega-institute/trureturing/issues/37427#issuecomment-7308434397)

## Triage

The proof gives the exact sign at every positive rank and establishes 12 as the least eventual cutoff.

## ASSUMED-UNVERIFIED

Hetyei published the generating function. Qi’s equation (4.10) and Qi–Zhang’s v2 equation (2.2) contain the reciprocal-logarithm formula with the pole term. Weniger tabulates the finite coefficients. OEIS A006252 cites Pólya, *Induction and Analogy in Mathematics*, Chapter I, Exercise 8, p. 9, and records Kotesovec’s 2018 asymptotic, whose leading term for $a_j/j!$ is $(-1)^{j-1}/(j(\log j)^2)$. That asymptotic gives eventual alternation without a numerical start. The exercise and its reported solution on p. 213 were unavailable in the accessible previews, so any explicit bound in Pólya remains unverified. The examined papers and sequence entries yielded no earlier proof of the exact cutoff. Priority remains undetermined. The sign correction applies to the inspected arXiv v1. The journal equation was unavailable for comparison. [Pólya book record](https://books.google.com/books?vid=ISBN9780691218304) · [A006252](https://oeis.org/A006252/internal) · [Weniger](https://arxiv.org/pdf/1005.0466v1#page=7) · [Qi](https://arxiv.org/pdf/1301.6845v1) · [Journal article](https://doi.org/10.1016/j.jcta.2010.01.003)
