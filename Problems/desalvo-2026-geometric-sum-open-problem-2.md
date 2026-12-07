---
slug: desalvo-2026-geometric-sum-open-problem-2
bibkey: desalvo2026negativestein
doi: 10.48550/arXiv.2611.00275
url: https://arxiv.org/abs/2611.00275v1
triage: theorem
motivation_gids:
  - D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.corrected_bounds
---

# DeSalvo’s second-order bound for geometric sums

## Problem

> **Open Problem 2 (Second-order bound for mean-matched geometric sums).** For $W=\sum_j X_j$, $X_j\sim\mathrm{Geom}(1-y_j)$, with $w=\bar y$, the first-order variation of the law of $W$ vanishes (§2) and the exact distance to $\mathrm{NB}(c,w)$ is second order in the spread in §5, while Corollary 2.14 is first order. Prove
> $$d_{\mathrm{TV}}(W,\mathrm{NB}(c,w)+\text{signed correction})\le C\sum_j(y_j-w)^2$$
> with $C$ explicit, in the manner of [2, 13].

The anchor is Stephen DeSalvo, *Stein’s method for negative binomial and hyper-negative-binomial laws, with applications*, arXiv:2611.00275v1, §6, p. 34. Remark 2.18 gives the independent-summand convention and identifies the arithmetic continuation probability $w=\bar y$ as the parameter of the shape-$c$ target. [Published question](https://arxiv.org/html/2611.00275v1#Thmopenproblem2) · [Versioned PDF](https://arxiv.org/pdf/2611.00275v1#page=34)

## Motivation

A signed quadratic correction captures the first nonzero variation of the law about homogeneous continuation probabilities. Vellaisamy and Upadhye’s Theorem 2.2 already gives an ordinary TV bound at the same target by taking all shapes equal to one and all success probabilities equal to $1-y_j$. [Prior ordinary bound](https://www.math.uni.wroc.pl/~pms/files/29.2/Article/29.2.2.pdf#page=5)

## Gap

The question calls for an explicit signed correction and its quadratic-spread estimate. References [2] and [13] provide techniques for signed approximations. The preregistration records the comparison with their expansions and with the ordinary and compound negative-binomial bounds. [Barbour–Čekanavičius](https://doi.org/10.1214/aop/1023481001) · [Čekanavičius–Roos](https://www.ism.ac.jp/editsec/aism/pdf/058_1_0187.pdf) · [Preregistration #40414](https://github.com/the-omega-institute/trureturing/issues/40414)

## Route

Let $P=\mathrm{NB}(c,w)$ and $T=2+\mathrm{NB}(c+2,w)$, with count-zero normalization for the unshifted laws. Write $S_r=\sum_j|y_j-w|^r$, $d=1-w$, and $M=\max_j y_j$. The quadratic coefficient gives the mass-zero correction $S_2(T-P)/(2d^2)$. For $A=P+S_2(T-P)/(2d^2)$, the signed distance uses half the sum of absolute coefficient differences. The Taylor bound and the convolution estimate give
$$
d_{\mathrm{TV}}(\mathcal L(W),A)\le\min\left\{\frac{9S_2}{2d^2},
  \frac{S_3}{3(1-M)^3}+\frac{S_2^2}{4(1-M)^4}\right\}.
$$

## Falsifier

At any admissible vector, a certified lower bound on the signed distance strictly above either displayed upper bound would refute the corresponding bound for this correction.

## Evidence

The count law in Lean is the finite Cauchy product of masses $(1-y_j)y_j^n$, representing the sum of independent geometric counts. The sum of the correction coefficients is zero. The pointwise endpoint also exhibits the positive ordinary-distance coefficient and bounds the error after subtracting its product with $S_2$. The separate ordinary-distance ratio limit fixes $c\ge 2$ and $w<1$ and assumes eventual mean $w$, open-unit coordinates, positive spread and a vanishing maximum deviation along the filter. Positivity is supplied by the eventual vectors at each pointwise application of the leading error estimate. [Approximation](../Blueprint/D5/S3/Analytic/PowerSeries/GeometricSum/Approximation.md) · [Pointwise theorem and limit](../Blueprint/D5/S3/Analytic/PowerSeries/GeometricSum/Correction.md)

## Triage

Theorem. The result covers every $c\ge 1$ with $0<y_j<1$, including shape one and homogeneous vectors. The explicit constant $9/(2(1-w)^2)$ is uniform in the shape and the vector at fixed arithmetic $w$. The approximation estimate also permits zero coordinates. The leading coefficient and fixed-mean limit give the additional quantitative scope registered in #40414. [Preregistration #40414](https://github.com/the-omega-institute/trureturing/issues/40414)

## ASSUMED-UNVERIFIED

Literature priority outside the bounded preregistration screen remains unverified. [Preregistration #40414](https://github.com/the-omega-institute/trureturing/issues/40414)
