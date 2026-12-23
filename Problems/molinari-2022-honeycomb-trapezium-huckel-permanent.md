---
slug: molinari-2022-honeycomb-trapezium-huckel-permanent
bibkey: molinari2022graphene
doi: 10.48550/arXiv.2206.14428
url: https://arxiv.org/abs/2206.14428v2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Permanental/HoneycombTrapeziumHuckelPermanent.result
---

# Molinari’s honeycomb Hückel permanent identity

## Problem

L. G. Molinari, *Graphene nanocones and Pascal matrices*, arXiv:2206.14428v2, §6, p. 10.

> Conjecture 3. The permanent and the determinant of $H_n(\mathbf{x},\mathbf{y})$ coincide. The same is true for $H_{k,n}(\mathbf{x},\mathbf{y})$.

Page 2 gives the parameters as “free parameters $x$ and $y$, or even by parameters $x_i$ and $y_i$ for each row.” [Version 2 PDF](https://arxiv.org/pdf/2206.14428v2)

### Statement echo

The triangle $H_n$ is the case $k=0$. The trapezium $H_{k,n}$ for $0\le k\le n$ keeps rows $k,\ldots,n$ with $2m+1$ sites at source row $m$, deleting the first $k^2$ indices from each axis. The existing `HoneycombTrapeziumHuckelDeterminant.huckel` uses those same sites and entries. For positive $m$ the horizontal neighbours have unit entries, and the two boundary entries are $y_m$ at $(0,2m)$ and $x_m$ at $(2m,0)$. The row-zero diagonal block has entry $x_0+y_0$. The adjacent vertical blocks are $R_m$ and $R_m^{\mathsf T}$, with unit entries of $R_m$ at $(2a+1,2a)$ for $0\le a<m$. [Version 2 PDF, pp. 4 and 9](https://arxiv.org/pdf/2206.14428v2)

The Lean claim quantifies over any type $R$ with a commutative-ring structure, every $k,n\in\mathbb N$, and independent $x,y:\mathbb N\to R$. It asserts
$\operatorname{per}(\operatorname{huckel}(k,n,x,y))=\det(\operatorname{huckel}(k,n,x,y))$.
The real and complex choices specialize this ring extension. The weights may vanish, and the identity includes rings with zero divisors and rings of characteristic two. At $k=n=0$ both sides equal $x_0+y_0$. The formal statement also covers $k>n$, where the site type is empty and both permutation sums equal $1$.

## Motivation

The paper supports Conjecture 3 with finite checks. The permanent counts the same permutation terms with unit signs, so an all-size identity follows if every supported permutation has positive sign. Issue #14287 records the original $k\le n$ target, the odd-cycle obligation relative to a rowwise rotation, and the empty extension at $k>n$. [Issue #14287](https://github.com/the-omega-institute/trureturing/issues/14287)

## Gap

The bounded literature screen recorded in #14287 found no publication explicitly settling Conjecture 3. The classical Kasteleyn route identifies the faces of the planar bipartite support graph and uses the rowwise rotation to fix the common sign at $+1$. The Lean proof derives the required parity directly from layer transitions. [Issue #14287](https://github.com/the-omega-institute/trureturing/issues/14287) · [Kenyon, *Lectures on dimers*, §§3.3–3.4](https://arxiv.org/abs/0910.3129v1)

## Route

Evaluate `huckel` at both weight functions constant one over $\mathbb Z$ and call the result $B$. For a supported permutation $\sigma$, compare it with the rowwise rotation $\rho$, which has sign $+1$ because all row lengths are odd. A moved point $a$ of a cycle factor $c$ of $\rho^{-1}\sigma$ obeys $B(\rho(c(a)),a)\ne0$. In the original site coordinates the nonloop support forces the four even and odd step rules.

The first-return map permutes the even diagonal sites in each nontrivial cycle. Comparing forward even traces and backward odd traces shows that this permutation preserves strict row order, so it fixes each start. The first return length is odd, so each nontrivial cycle factor has sign $+1$. This gives sign $+1$ for $\sigma$. Every unsupported permutation has a zero entry in $B$ at some selected site pair, which forces a zero entry for arbitrary weights. The determinant and permanent thus agree term by term.

## Falsifier

A commutative ring, natural dimensions with $k\le n$, and weight functions witnessing unequal sums would refute the source-range identity or its ring extension, according to the ring. A negative-sign permutation selecting only nonzero entries of $B$ would refute the support criterion.

## Evidence

Lean compiled `LayeredCycleParity`, `HoneycombTrapeziumHuckelPermanent`, and the endpoint’s Reg mirror with warnings treated as errors. The settling declaration is `D5/S3/Combinatorics/Permanental/HoneycombTrapeziumHuckelPermanent.result`, with type `claim`. Its inspected axiom closure is `propext`, `Classical.choice`, and `Quot.sound`.

The endpoint registration reached `declared_validated` for the actual `Matrix.permanent` and `Matrix.det` readouts on the Hückel matrix under the complete telescope of `claim`. The telescope includes the implicit type, its captured `CommRing` instance, both dimensions, and both weight functions. The continuation is recorded as unknown.

Two support registrations remain pending under §3.9. They concern the exact support-cardinality readout in `LayeredCycleParity.odd_card_support_of_layered_cycle` and the exact permutation-sign readout in `LayeredCycleParity.sign_eq_one_of_layered_support`. Each needs a compiled source reconstruction and sensitivity and variation evidence under its original hypotheses. [Issue #41845](https://github.com/the-omega-institute/trureturing/issues/41845)

## Triage

Tier 1 named conjecture from the 2022 paper. The admission basis is `open-problem-resolution`, the resolution kind is `proved`, and utility is `none` for the all-size structural identity. [Issue #14287](https://github.com/the-omega-institute/trureturing/issues/14287)

## ASSUMED-UNVERIFIED

Publication history and priority beyond the recorded bounded search remain unverified.
