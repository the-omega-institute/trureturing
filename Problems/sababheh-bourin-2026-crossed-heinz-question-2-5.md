---
slug: sababheh-bourin-2026-crossed-heinz-question-2-5
bibkey: sababhehbourin2026crossedheinz
doi: 10.48550/arXiv.2610.04567
url: https://arxiv.org/abs/2610.04567v2
triage: theorem
motivation_gids:
  - D5/S3/Quantum/Schatten/ProductLogMajorization.horn_weak_log_majorization
---

# The crossed-Heinz weak log-majorization parameter sets

## Problem

Sababheh and Bourin, *Crossed-Heinz Inequalities*, arXiv:2610.04567v2,
Section 2, Question 2.5, ask:

> Fix a dimension \(n\ge 2\). For which parameters \(t\in(0,1)\) does the weak
> log-majorization \(s(C_t(A,B))\prec_{w\log}s(A+B)\) hold for all positive
> matrices \(A,B\in \mathbb M_n\)?

Section 1 fixes the complex positive semidefinite cone and
\(C_t=A^tB^{1-t}+B^tA^{1-t}\). The relation in Section 2 means
\(\prod_{j=1}^{k}s_j(C_t)\le\prod_{j=1}^{k}s_j(A+B)\) for every integer
\(1\le k\le n\), with decreasing singular values. Positive powers at zero
eigenvalues are zero.

[Versioned source](https://arxiv.org/html/2610.04567v2#S2.Thmtheorem5)

## Motivation

The prefix products give the norms of all exterior powers, ending with the
absolute determinant. This asks where the multiplicative comparison holds
throughout the interval in every fixed dimension.

## Gap

The original Proposition 2.2 supplies the affirmative midpoint. Theorem 3.6
and Tian–Xu's Theorem 1.1 give unitarily invariant norm comparisons. Those
comparisons concern additive prefixes. The determinant and intermediate
products are part of the source question.

[Preregistration and evidence scope](https://github.com/the-omega-institute/trureturing/issues/38150)

## Route

In order two, diagonalize one input and express the other through its two
eigenvalues and their spectral overlap. The crossed determinant is the
interpolation of the two commuting endpoint determinants minus the product
of the four spectral differences times the overlap variance. Scalar Young
bounds the interpolant, and each correction is at most the determinant of
the sum. The Tian–Xu contraction decomposition supplies the first prefix.

At the midpoint, the crossed sum lies between the negative of the sum and
the sum in Loewner order. Conjugate by an inverse square root of a strictly
positive regularization of the sum, and apply Horn's product inequality
twice. Continuity includes singular pairs.

For each nonmidpoint \(t\), border positive definite matrices \(P,Q\) of
order two by taking \(A=P\oplus0\) and
\(B=T_\varepsilon Q T_\varepsilon^*\), where
\(T_\varepsilon=[I_2;\varepsilon w^*]\). The scaled determinant cofactors
extend continuously through \(\varepsilon=0\). Their limiting comparison
is the quadratic form of the crossed expression for \(P^{-1},Q^{-1}\),
compared with the quadratic form of their sum. Unequal scales on two
rank-one inputs yield a strict excess when \(t\ne\tfrac12\), using an
integer \(L\) with \(L^{|2t-1|}>10/3\). A small positive diagonal perturbation
and then a small positive lift parameter preserve strictness. Zero padding
preserves the third prefix in higher dimension.

## Falsifier

In order two, a strict violation at either prefix contradicts the
affirmative classification. At the midpoint, a strict violation at any
prefix and any dimension contradicts it. At each excluded parameter,
the order-three family must produce a strict third-prefix violation
for some finite choice of its parameters.

## Evidence

The ordinary proof gives \(J_2=(0,1)\) and \(J_n=\{\tfrac12\}\) for every
\(n\ge3\). The candidate Lean declaration is
`D5/S3/Quantum/Schatten/CrossedHeinzLogMajorization.classify`.
Its scope is all complex PSD pairs, every \(1\le k\le n\) and the crossed
order of both factors. An independent ordinary-proof review confirmed the
classification and its scope.

The rational \(t=1/4\) instance has absolute determinant ratio between 1.5571
and 1.5572 under independent outward-rounded evaluation. The proof's
exponent-dependent family supplies the universal exclusion. The shifted
singular-value inequality in the source's Question 2.4 has its own scope.

[Issue with source and review scope](https://github.com/the-omega-institute/trureturing/issues/38150)

## Triage

Theorem. The classification has an affirmative order-two case, an
affirmative midpoint in all dimensions, and strict excluded parameters
witnessed by the third prefix. Horn's multiplicative inequality supplies
the product step in the midpoint proof.

## ASSUMED-UNVERIFIED

Lean elaboration, kernel acceptance and publication remain pending for
this draft. The bounded literature screen leaves Nicolas's full text
and global priority unverified. The checked ordinary proof and the
rational interval check support the respective mathematical claims
in Evidence.
