---
slug: oboudi-2013-starlike-tree-order
bibkey: oboudi2013starlikeorder
doi: 10.48550/arXiv.1303.3222
url: https://arxiv.org/abs/1303.3222v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Polynomials/OboudiStarlikeOrderRefutation.result
---

# Oboudi's Conjecture 3 on starlike trees

## Problem

Mohammad Reza Oboudi states Conjecture 3 in §6, printed p. 13.
[Original preprint](https://arxiv.org/pdf/1303.3222v1)

> Conjecture 3. Let n₁ ≥ ··· ≥ nₖ ≥ 2 and m₁ ≥ ··· ≥ mₖ ≥ 2. Let T₁ and T₂ be two trees of order n and maximum degree k such that T₁ = T(n₁, …, nₖ) and T₂ = T(m₁, …, mₖ). Then (n₁, …, nₖ) ≻ (m₁, …, mₖ) if and only if T(m₁, …, mₖ) ≻ T(n₁, …, nₖ).

The Lean proposition quantifies over natural orders and degrees, both
weakly decreasing tuples on Fin k with entries at least two, and both
simple graphs on Fin n. Each graph is a tree with maximum degree k.
The definition introducing Figure 3 appears in §4, printed p. 6.
A vertex equivalence identifies a degree-k center and the disjoint
paths left by deleting it. The strict tuple comparison is decided at
the first differing coordinate. In the strict graph comparison, the
polynomials must differ, and the left endpoint is the greatest real
root of the first graph's polynomial, that of the tree with tuple m.

## Motivation

The proposed rule would compare these trees by their sorted arm tuples
alone. Theorem 14 supplies the comparison when the tuple with the
lexicographic lead also majorizes the other tuple.

## Gap

The conjecture extends the comparison to pairs whose prefix sums cross.
The bounded literature screen located no prior resolution of the exact
fixed-degree tuple equivalence. The publisher lists Oboudi's *On the largest
real root of independence polynomials of trees*, *Ars Combinatoria* 137
(2018), pp. 149–164. The publisher's entry and the zbMATH summary establish
the citation. The article's full text and its treatment of the exact
equivalence remain unverified. [Preregistration #38669](https://github.com/the-omega-institute/trureturing/issues/38669) · [Journal contents](https://combinatorialpress.com/ars/vol137/) · [zbMATH](https://zbmath.org/6890319)

Beaton and Cameron cite the 2018 paper in Questions 4.1–4.2 on degree
sequences and independence equivalence and in Conjecture 4.5 on
comparability of arbitrary equal-order trees. Their counterexample in
Figure 17 includes a tree with two branching vertices, outside the
starlike family. [Beaton–Cameron, §4](https://arxiv.org/pdf/2006.05511)

## Route

Take the ten-vertex trees with tuples $a=(6,3,3)$ and $b=(5,5,2)$.
The paths after center deletion have orders $(5,2,2)$ and $(4,4,1)$.
Let $q=I(T(a),X)$ and $p=I(T(b),X)$. The independent-set counts give

$$
q=1+10X+36X^2+57X^3+38X^4+7X^5,
\qquad p=1+10X+36X^2+57X^3+39X^4+10X^5.
$$

There is a real root of $p$ between $-1$ and $0$ by continuity, since
$p(-1)=-1$ and $p(0)=1$. Its real root set is finite. The expression
$(1+10x)+x^2((36+57x)+x^2(39+10x))$ is positive for $x\ge-1/32$.
Thus $-1/32$ lies strictly between the greatest real root of $p$ and zero.

## Falsifier

The first entries give $a\succ b$. The graph comparison would require
$p(-1/32)\le q(-1/32)$, but their difference there is $29/33554432>0$.

## Evidence

The theorem `D5/S3/Combinatorics/Graph/Polynomials/OboudiStarlikeOrderRefutation.result` proves the literal negation
of `claim`. The typed Blueprint claim records the refutation. The proof
checks the tree and rooted-path conditions, counts independent sets in
both graphs, and proves the strict inequality in the required root
interval. The axiom closure is `propext`, `Classical.choice` and
`Quot.sound`. The designated refutation is the sole authored public
theorem.

## Triage

**Proved.** The sorted prefix sums are $(6,9,12)$ and $(5,10,12)$.
Their crossing places the pair outside the majorization hypothesis of
Theorem 14. The Lean proof gives $p(x)-q(x)=x^4(1+3x)$ for every real $x$.
The degree-four term controls the sign near zero. In particular,
$-1/32\le x<0$ gives a positive difference throughout that portion of
the required comparison interval. The lexicographic implication is
false outside the majorization hypothesis. Theorem 14 continues to give
the comparison in its stated scope.

**Open here.** Totality of the graph order across every fixed-order,
fixed-maximum-degree family in §6 remains unsettled by this result.

## ASSUMED-UNVERIFIED

Exhaustive literature coverage and worldwide priority remain unverified.
