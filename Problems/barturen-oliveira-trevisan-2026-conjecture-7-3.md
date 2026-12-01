---
slug: barturen-oliveira-trevisan-2026-conjecture-7-3
bibkey: barturenoliveiratrevisan2026midrange
doi: 10.48550/arXiv.2611.36281
url: https://arxiv.org/html/2611.36281v1#S7.Thmtheorem3
triage: theorem
motivation_gids:
  - D5/S3/QuadraticForms/StructuredRankOneInertia.block_counts
  - D5/S3/Combinatorics/SpectralGraph/BonettoSignature.posIndex_le_of_form
---

# Barturén–Oliveira–Trevisan Conjecture 7.3

## Problem

Conjecture 7.3 (“First-order law”) in Section 7 of arXiv:2611.36281v1
states:

> For every $\delta>0$, uniformly over the trees $T$ with $p\le k_n-1$
> and $\theta_{j(T)}(F_2)\le-\delta$, one has
>
> $$1-\alpha_0(T)=\frac{2}{2-n\,\theta_{j(T)}(F_2)}+o\!\left(\frac1n\right).$$

For a finite simple tree $T$ on any finite vertex type $V$, put
$n=|V|$, let $p$ count its degree-one vertices, and put
$k=k_n=\lceil n/2\rceil$ and $j=j(T)=k-p$. Let $V_2$ be the set
of all degree-two vertices and $F_2=T[V_2]$ their full induced forest.
The ordered adjacency eigenvalues of $F_2$ are increasing and count
multiplicity. Write $\theta=\theta_j(F_2)$.

The real matrix $A_\alpha(T)=(1-\alpha)A(T)+\alpha D(T)$ uses the
ordinary adjacency matrix and diagonal degree matrix. The success set
contains the parameters in the full interval $[1/2,1]$ for which the
$k$-th increasing eigenvalue of $A_\alpha(T)$ is at most
$\operatorname{tr}(A_\alpha(T))/n$. For a tree of positive order this
mean is $\alpha(2-2/n)$. The parameter $\alpha_0$ is the greatest
element of that success set.

## Motivation

The conjecture identifies the leading correction to the last successful
parameter for each eligible tree, uniformly at fixed negative spectral
gap from zero. The earlier $\alpha\le 1/2$ result establishes the
midrange inequality in a different part of the parameter interval.
Section 7's bounds locate the transition, and the conjecture asks for
its leading coefficient in terms of the full degree-two forest.

## Gap

The source's sufficient comparison in Theorem 7.1 uses a pruned forest.
Its failure criterion uses the full forest but the two criteria alone
leave the first-order coefficient undetermined. The checked literature
and public result registries returned no exact prior settlement in
their bounded search scope.

## Route

For $n\ge5$ and $p<k$, the degree sum gives $1\le j\le |V_2|$.
Set $\kappa=-\theta$ and $s=(1-\alpha)/\alpha$. The centered matrix
divided by $\alpha$ has middle block $(2/n)I+sA(F_2)$.
Summing edge-form inequalities for $0\le s\le1/3$ gives upper and lower
block-diagonal comparisons with middle error $6s^2$. The outside blocks
each have exactly $p$ negative eigenvalues and zero nullity.

With $b(s)=2/n-\kappa s$, inertia comparison implies success when
$b(s)+6s^2\le 0$ and failure when $b(s)-6s^2>0$.
If $\kappa>0$, $n\kappa\ge9$, and $n\kappa^2\ge54$, then
$s=3/(n\kappa)$ is successful. Continuity and compactness give a least
successful $s_0$ in the full reparametrized interval. The two comparisons
and minimality yield $|b(s_0)|\le6s_0^2$. The order-reversing map
$\alpha=1/(1+s)$ gives the greatest success in the original interval.
The nonnegative map $s\mapsto s/(1+s)$ is $1$-Lipschitz.

Consequently, under the $5,9,54$ thresholds,
$$\left|(1-\alpha_0)-\frac{2}{2-n\theta}\right|
\le\frac{54}{\kappa^3n^2}.$$
For every $\delta>0$ and $\epsilon>0$ one $N$ works for all such finite
trees with $n\ge N$, $p<k$, and $\theta\le-\delta$. The rank is valid,
the greatest success exists, and the error is at most $\epsilon/n$.

## Falsifier

An omitted eligible tree, a different ordered rank or induced graph,
or a crossing restricted to a proper subinterval would fail source
fidelity. A tree family with a fixed positive $\delta$ whose scaled
error stays bounded away from zero would refute the conjecture.

## Evidence

The source is the 26 November 2026 version, Section 7, Conjecture 7.3,
PDF page 25, TeX label `conj:firstorder`. The Lean declarations
`D5/S3/Combinatorics/SpectralGraph/TreeMidrangeCrossing.quantitative` and
`D5/S3/Combinatorics/SpectralGraph/TreeMidrangeCrossing.result`
implement the estimate and the uniform law. Both use
`Classical.choice`, `Quot.sound`, and `propext` on the Mathlib
backend. The latter declaration carries the typed resolution. The
[preregistration](https://github.com/the-omega-institute/trureturing/issues/36440)
identifies the exact source and search scope.

## Triage

`theorem`. This is a named external conjecture about the uniform
first-order coefficient on the fixed-gap family. Both proof shapes are
`content`. The admission basis is `open-problem-resolution` and
the utility is `none` for the universal symbolic theorem.

### What the settlement shows

The edge-form bounds and inertia give the leading coefficient on the
full forest. The least point of the closed success set locates the
actual last crossing. The argument works with repeated eigenvalues and
does not use individual eigenvectors or consecutive spectral gaps.

The degree-structure calculation uses the centered leaf contribution
$-p$, where the source prints $n-p$. It gives
$p=2+\sum_{d_v\ge3}(d_v-2)$ and thus at most $p-2$ hubs.
In an exact Schur elimination, the hub block in the inverse must include
the leaf-elimination correction. The direct form comparison accounts
for those couplings without using that inverse.

## ASSUMED-UNVERIFIED

The critical regime $\theta\to0$ and the optimal quantitative constant
remain open here. The bounded public search leaves unindexed prior
proofs outside its coverage. The four-slot Reg audit remains unfinished
under the linked concrete-gap exception. The missing evidence is
source selection through the crossing set and the rank-dependent
forest eigenvalue, together with whole-family intervention and
sensitivity. [Reg issue #36491](https://github.com/the-omega-institute/trureturing/issues/36491)
