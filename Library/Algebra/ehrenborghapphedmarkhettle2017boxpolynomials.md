---
bibkey: ehrenborghapphedmarkhettle2017boxpolynomials
authors: Richard Ehrenborg, Alex Happ, Dustin Hedmark, Cyrus Hettle
year: 2017
title: "Box polynomials and the excedance matrix"
doi: 10.48550/arXiv.1708.09804
url: https://arxiv.org/abs/1708.09804v1
claim: "Theorem 2.6 expresses the box polynomial as an iterated forward difference, and Proposition 8.4 identifies it with the rightmost column of the excedance matrix. Conjecture 9.7 asks for a uniform O(m sqrt(n)) bound on the imaginary parts of roots of B_{m,n}."
strata_touched: []
license: citation-only
triage: anchor
---

# Ehrenborg, Happ, Hedmark and Hettle (2017), box polynomials

## Verified locator

- [DOI 10.48550/arXiv.1708.09804](https://doi.org/10.48550/arXiv.1708.09804)
- [arXiv v1](https://arxiv.org/abs/1708.09804v1)
- [Definition 2.1, p. 2](https://arxiv.org/pdf/1708.09804v1#page=2)
- [Conjecture 9.7, p. 22](https://arxiv.org/pdf/1708.09804v1#page=22)
- [§7, pp. 16–18](https://arxiv.org/pdf/1708.09804v1#page=16)

## Source and root bound

Definition 2.1 defines the box polynomial $B_{m,n}(x)$ by summing $\prod_{j=1}^m(x+\lambda_j)$ over integer lists $n\ge\lambda_1\ge\cdots\ge\lambda_m\ge0$. Proposition 2.4 gives its recursion and boundary values. Theorem 2.6 gives $B_{m,n}(x)=\Delta^n x^{m+n}/n!$, where $\Delta f(x)=f(x+1)-f(x)$. Theorem 7.1 places every root on $\operatorname{Re}z=-n/2$. Corollary 7.2 gives simplicity for $n>0$, and Theorem 7.6 bounds the absolute ordinates by $mn/\pi$. Conjecture 9.7 asks for a bound of order $m\sqrt n$ with a constant uniform in both indices. [Definition 2.1, p. 2](https://arxiv.org/pdf/1708.09804v1#page=2) · [Proposition 2.4, p. 3](https://arxiv.org/pdf/1708.09804v1#page=3) · [Theorem 2.6, p. 4](https://arxiv.org/pdf/1708.09804v1#page=4) · [Theorem 7.1 and Corollary 7.2, p. 16](https://arxiv.org/pdf/1708.09804v1#page=16) · [Theorem 7.6, p. 17](https://arxiv.org/pdf/1708.09804v1#page=17) · [Conjecture 9.7, p. 22](https://arxiv.org/pdf/1708.09804v1#page=22)

Definition 8.1 defines the excedance matrix using the coefficients of the ordered words $a^i b^j$ in the sum of words with $m$ letters $a$ and $n$ letters $b$, under the relation $ba=ab+a+b$. Proposition 8.4 identifies the rightmost column with the coefficients of $B_{m,n}$. Question 9.10 asks for a two-variable forward-difference description of the whole matrix. Conjecture 9.8 asks about total nonnegativity after reversing its rows. [Definition 8.1 and Proposition 8.4, p. 19](https://arxiv.org/pdf/1708.09804v1#page=19) · [Conjecture 9.8 and Question 9.10, p. 22](https://arxiv.org/pdf/1708.09804v1#page=22)

Question 9.4 asks for a combinatorial explanation of the relation between odd-block partitions and partitions with prescribed parity of their ordered block minima. Question 9.5 asks for a sign-reversing involution proof of the odd-block enumeration stated as Corollary 4.7. [Propositions 4.2–4.3, pp. 10–11](https://arxiv.org/pdf/1708.09804v1#page=11) · [Corollary 4.7, p. 12](https://arxiv.org/pdf/1708.09804v1#page=12) · [Questions 9.4 and 9.5, p. 21](https://arxiv.org/pdf/1708.09804v1#page=21)

For $m\ge 2$, the $[X^{m-2}]$ coefficient of the centered monic polynomial $B_{m,n}(X-n/2)/\binom{m+n}{m}$ is $nm(m-1)/24$, the sum of the squares of the positive ordinates with multiplicity. Consequently each squared ordinate is at most $nm(m-1)/24$, and the full sum over roots is $nm(m-1)/12$. The squared bound is attained for $m=2,3$ when $n>0$. A constant box polynomial has no roots. The linear case and $n=0$ have zero ordinates. [Complete derivation and boundary cases](../../Problems/ehrenborg-happ-hedmark-hettle-2017-box-polynomial-root-bound.md)

Hedmark's dissertation states the same question as Conjecture 3.3.8. Pólya and Obreschkoff are credited for the vertical-line result in the source, and central factorial numbers give the centered coefficients. Marcus–Spielman–Srivastava's 2015 finite free transform bound yields $O(m+\sqrt{mn})$ for this family by the specialization in the proof dossier, covering the uniform conjectured order. Priority for an explicit box-polynomial account and the exact square sum remains undetermined. [Hedmark (2017)](https://uknowledge.uky.edu/math_etds/48/) · [Qi–Taylor](https://arxiv.org/abs/2204.05612v4) · [Marcus–Spielman–Srivastava (2015 preprint)](https://arxiv.org/abs/1504.00350v1)
