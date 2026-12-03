---
bibkey: hetyei2010stronglybernoulli
authors: Gábor Hetyei
year: 2010
title: "Enumeration by kernel positions for strongly Bernoulli type truncation games on words"
doi: 10.1016/j.jcta.2010.01.003
url: https://arxiv.org/abs/0912.0573v1
claim: "Conjecture 6.10 asks whether n times the losing-word count at rank n-1 exceeds the count at rank n, for every n at least 12."
strata_touched: []
license: citation-only
triage: anchor
---

# Hetyei’s flat Bernoulli truncation game

At rank $n$ the positions are words with digits $1\le u_i\le i$. A move cuts to a prefix of length $1\le m<n$ if $u_{m+1}<u_j$ for every $m+1<j\le n$. The empty word and the rank-1 word are terminal in normal play. The unique reachable losing prefix of each winning word follows by restricting the legality of the shorter cut to any longer prefix. There are $n!/(m!(n-m))$ legal extensions of each fixed prefix of rank $m$. For the losing counts $\kappa_n$, this yields

```math
H(z)=\sum_{n\ge1}\frac{\kappa_n}{n!}z^n
=\frac{z}{(1-z)(1-\operatorname{Log}(1-z))}.
```

Hetyei credits the same generating function in equation (15) to Proposition 7.3 of his earlier paper. [Rules and equations (15)–(17)](https://arxiv.org/pdf/0912.0573v1#page=17) · [Earlier paper](https://doi.org/10.1016/j.aam.2008.11.001)

For $F(z)=(1-z)H(z)/z=\sum_{j\ge0}c_jz^j$, one has $(j+1)!c_j=\kappa_{j+1}-(j+1)\kappa_j$ for $j\ge1$. Thus the equivalent assertion for $K_j=\kappa_{j+1}/(j+1)$ is $jK_{j-1}>K_j$ for $j\ge11$. Corollary 6.8 identifies $K_j$ with permutations admitting consecutive blocks of length at least two, each ending in its minimum and starting in its second smallest letter. The first smaller letter forces each block end. A089064 has $K_{-1}=0$ as its initial term. Hetyei’s §4 connected permutations (A003319) belong to the instant Bernoulli game. [Corollary 6.8](https://arxiv.org/pdf/0912.0573v1#page=18) · [A089064](https://oeis.org/A089064) · [A003319](https://oeis.org/A003319)

Equations (21)–(22) identify $j!c_j=(-1)^ja_j$, with $`a_j=\int_0^\infty x^{\underline j}e^{-x}\,dx`$. The equivalent integral inequality in equation (23) is $(-1)^ja_j<0$ for $j\ge11$. The inspected arXiv v1 prints $>0$. The text of the corresponding journal equation remains unverified. [Conjecture 6.10 and equations (21)–(23)](https://arxiv.org/pdf/0912.0573v1#page=19) · [Journal record](https://doi.org/10.1016/j.jcta.2010.01.003)

Let $\rho=e-1$ and $d(x)=((\log(x-1)-1)^2+\pi^2)^{-1}$ for $x>1$. Substitution in the reciprocal-logarithm formula gives the coefficient identity

```math
c_j=\frac{e(-1)^j}{\rho^{j+1}}-I_j,
\qquad I_j=\int_1^\infty \frac{d(x)}{x^{j+1}}\,dx>0.
```

The $1/w$ term missing from Berg–Pedersen’s preprint equation (33), as identified by Qi and Zhang, produces the pole $e/(z+\rho)$. The odd coefficients are negative. For even indices $B_m=\rho^{2m+1}I_{2m}$ is the moment of order $m$ of $(\rho/x)^2$ under the positive finite measure $`\rho d(x)\,dx/x`$. Cauchy–Schwarz makes $B_{m+1}/B_m$ nondecreasing. The exact values $10!c_{10}=9552$ and $12!c_{12}=-519312$ imply $B_5<e<B_6$, which forces $B_m>e$ for every $m\ge6$. Thus the least eventual game cutoff is 12, with a strict reversal at rank 11 of $105072$. [Qi, equation (4.10)](https://arxiv.org/pdf/1301.6845v1) · [Qi and Zhang, Lemma 2.1 and Remark 5.2](https://arxiv.org/pdf/1301.6425v2) · [Berg and Pedersen, preprint equation (33)](https://arxiv.org/pdf/0912.2185#page=12) · [Full derivation](../../Problems/hetyei-2010-flat-bernoulli-cutoff.md)

## Verified locator

Gábor Hetyei, *Journal of Combinatorial Theory, Series A* **117** (2010), no. 8, pp. 1107–1126. [DOI 10.1016/j.jcta.2010.01.003](https://doi.org/10.1016/j.jcta.2010.01.003)

The versioned source is arXiv:0912.0573v1, §6, printed pp. 16–20. Lemma 6.1 and Theorem 6.2 on p. 16 give the game model and the kernel-position count. Equation (15) on p. 17 gives the generating function. Corollary 6.8 on p. 18 identifies the block permutations. Conjecture 6.10 on p. 19 states $n\kappa_{n-1}>\kappa_n$ for $n\ge12$ and its equivalent in terms of the $K_j$. Equations (21)–(23) on p. 20 give the integral formulation. [Version record](https://arxiv.org/abs/0912.0573v1) · [Section 6 PDF](https://arxiv.org/pdf/0912.0573v1#page=16) · [Conjecture 6.10](https://arxiv.org/pdf/0912.0573v1#page=19)

## Historical attribution

Qi and Zhang also credit the correction to Zhang’s 2013 master’s thesis. Its text remains unchecked. [Qi and Zhang, v2 Remark 5.2 and reference 18](https://arxiv.org/pdf/1301.6425v2#page=9)

Weniger’s §6 equation (6.4) and Table 1 give the finite coefficients $j!c_j$ in the last column. OEIS A006252 cites Pólya’s Chapter I Exercise 8, p. 9, for the sequence and records Kotesovec’s asymptotic, which supplies eventual alternation without an explicit start. The Pólya exercise and the reported solution on p. 213 remain unread in the accessible previews. Whether they give a numerical threshold remains unverified. [Weniger, Table 1](https://arxiv.org/pdf/1005.0466v1#page=7) · [Pólya book record](https://books.google.com/books?vid=ISBN9780691218304) · [A006252](https://oeis.org/A006252/internal)

The inspected Stirling-number work of Wang concerns nonnegativity for set partitions. The Stirling shave article treats the two-word domino game. The checked material on those games and sequences and the cited analytic sources did not supply an earlier proof of the exact flat-game threshold. Priority for that threshold remains undetermined. [Wang](https://arxiv.org/abs/2504.21176) · [Stirling shave](https://arxiv.org/abs/2011.11518) · [Source proof on issue #37427](https://github.com/the-omega-institute/trureturing/issues/37427#issuecomment-7308434397)
