---
slug: chen-wang-zhang-2016-question-4-2-leaf-hyper-wiener
bibkey: chenwangzhang2016hyperwiener
doi: 10.48550/arXiv.1702.05303
url: https://arxiv.org/abs/1702.05303v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Distances/TreeTransmission
---

# The leaf hyper-Wiener ratio in Question 4.2

## Problem

Let \(T\) be a finite simple tree of order \(n\ge 8\) and \(w,u\) an
ordered pair of leaves. Write \(ww_T(v)=\sum_x(d_T(v,x)^2+d_T(v,x))\),
where \(d_T\) is ordinary shortest-path distance and the sum runs over
all vertices. Choose integers \(k\ge 1\) and \(0\le s\le 2k\) with
\(4n=k^2+s\). Question 4.2 asks whether
\[
\frac{ww_T(w)}{ww_T(u)}
\le 1+3\,\frac{(r-1)(-r^2+(n-3)r+2n)+2r-4n+6}
{(r+4)r(r-1)+6(3n-2r-3)}.
\]
The parameter \(r\) is \(\lfloor 2\sqrt n\rfloor-2\) for \(0\le s\le k-6\)
and \(\lfloor 2\sqrt n\rfloor-1\) for \(k-5\le s\le 2k\). The question
proposes attainment at \(T(n,r)\).
[Journal, §4.1, p. 754](https://match.pmf.kg.ac.rs/electronic_versions/Match76/n3/match76n3_745-760.pdf#page=10) · [arXiv v1, p. 8](https://arxiv.org/pdf/1702.05303v1#page=8) · [Preregistration #45879](https://github.com/the-omega-institute/trureturing/issues/45879)

## Motivation

Tree transmission sums ordinary distances from a vertex. The local
hyper-Wiener index adds a quadratic weight, so moving the same leaves
changes the two endpoint sums by different amounts. The question
asks whether the prescribed comet parameter still gives a universal
bound for the ratio.
[Tree transmission](../Blueprint/D5/S3/Combinatorics/Graph/Distances/TreeTransmission.md)

## Gap

The inequalities \(k^2\le 4n<(k+1)^2\) identify \(k\) with
\(\lfloor 2\sqrt n\rfloor\). A strict violation with this parameter
choice refutes the upper bound even within the family of comets
considered in the paper. The source uses signed subtraction in the
formula and a positive denominator at the witness.

## Route

Take the path \(0\!-\!1\!-\!2\!-\!3\!-\!4\!-\!5\), and join each of
\(6,\ldots,12\) directly to \(1\). The graph is a connected tree with
twelve edges, and \(u=0\) and \(w=5\) have degree one. The path vertices
contribute \(70\) to each endpoint sum. The seven remaining vertices
are at distance \(2\) from \(u\) and \(5\) from \(w\), giving
\(ww_T(u)=70+7\cdot6=112\) and \(ww_T(w)=70+7\cdot30=280\).

Here \(n=13\), \(k=7\) and \(s=3\), with \(52=49+3\) and
\(2=k-5\le3\le14=2k\), so the second branch gives \(r=6\).
The numerator and denominator inside the printed fraction are \(216\)
and \(444\), giving \(1+3\cdot216/444=91/37\).
The ratio is \(280/112=5/2>91/37\).

## Falsifier

For the universal bound a falsifier is a finite simple tree and an
ordered pair of degree-one vertices satisfying the order and parameter
guards with a strictly larger ratio. The proposed instance would fail
if any tree or leaf guard failed, the shortest-path sums differed from
the stated values, or the exact comparison failed.

## Evidence

Lean checks the edge list, treehood, degree-one guards, shortest-path
distances and rational comparison in the proof of the literal negation
of the universal inequality. GPT Pro proposed the witness in #45879.
[Lean source](../D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion42.lean) · [Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion42.md)

## Triage

Tier 1, a numbered question in a refereed paper.

- **Proved.** The Lean result refutes the universal inequality in
  Question 4.2. At \(n=13\), the prescribed \(r=6\) gives a bound of
  \(91/37\), and the ordered leaves of \(T(13,5)\) give \(5/2\). Any
  upper bound valid for every tree of order 13 must be at least \(5/2\).
  [Lean source](../D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion42.lean)
- **Computed.** The prescribed \(T(13,6)\) attains \(364/148=91/37\)
  for the far path endpoint over a leaf adjacent to the hub. Shortening
  the path by one and attaching the freed vertex directly to the hub
  gives \(T(13,5)\). The numerator drops to \(280\) and the denominator
  drops proportionally more, to \(112\), so the ratio increases by
  \(3/74\). The parameter rule therefore misses a better choice inside
  the proposed comet family.
  [Journal, Definition 3.1](https://match.pmf.kg.ac.rs/electronic_versions/Match76/n3/match76n3_745-760.pdf#page=6) ·
  [Question 4.2](https://match.pmf.kg.ac.rs/electronic_versions/Match76/n3/match76n3_745-760.pdf#page=10)
- **Computed.** Enumeration by leaf insertion up to isomorphism
  reproduces the maximizing shapes and ratios in all nine rows of
  Table 1. In the range of Question 4.2 this verifies its bound and
  attainment at \(n=8,9,10\), with \(T(8,4)\), \(T(9,4)\) and \(T(10,5)\)
  giving \(50/29\), \(15/8\) and \(95/47\), respectively. The same shapes
  maximize the ordinary leaf distance-sum ratio at these three orders,
  as in the leaf-to-leaf part of the remark after Question 4.4.
  [Journal, Table 1](https://match.pmf.kg.ac.rs/electronic_versions/Match76/n3/match76n3_745-760.pdf#page=11) ·
  [Remark](https://match.pmf.kg.ac.rs/electronic_versions/Match76/n3/match76n3_745-760.pdf#page=12)
- **Proved in the paper.** Proposition 4.1's branch relocation
  still reduces the search for a leaf-to-leaf maximizer to trees
  whose off-path branches attach at the neighbor of the denominator
  leaf. The witness has this form. Proposition 4.3 gives its own
  relocation proof for the leaf-to-hyper-centroid ratio. Each proof
  uses the distance changes under relocation independently of the
  proposed bound.
  [Journal, Proposition 4.1](https://match.pmf.kg.ac.rs/electronic_versions/Match76/n3/match76n3_745-760.pdf#page=9) ·
  [Proposition 4.3](https://match.pmf.kg.ac.rs/electronic_versions/Match76/n3/match76n3_745-760.pdf#page=11)
- **Computed.** Question 4.4 compares a leaf with a hyper-centroid,
  a vertex minimizing \(ww_T\). In the witness, vertex \(1\) is the
  unique hyper-centroid with sum \(56\), so its largest ratio for
  Question 4.4 is \(280/56=5\). At order 13, the two possible parameters
  \(4\) and \(5\) in Equation (7) give \(100/19\) and \(5\), respectively.
  The witness satisfies the proposed upper bound with either parameter.
  [Journal, Question 4.4](https://match.pmf.kg.ac.rs/electronic_versions/Match76/n3/match76n3_745-760.pdf#page=12)
- **Unresolved here.** Maximizing over comet parameters is a candidate
  repair. An upper bound for all trees would also have to control
  the off-path components allowed by Proposition 4.1, which can
  extend beyond leaves at the hub. The exact order-13 maximum over
  all trees and the general replacement bound remain unverified
  here. The general maximum in Question 4.4 and the proposed minimum
  for the same leaf-to-hyper-centroid ratio in journal Question 4.5
  (arXiv v1 Question 4.6) remain outside this settlement. The bounded
  literature search found no earlier settlement of Question 4.2 in
  the sources screened.
  [Journal, Question 4.5](https://match.pmf.kg.ac.rs/electronic_versions/Match76/n3/match76n3_745-760.pdf#page=13) ·
  [arXiv v1, Question 4.6](https://arxiv.org/pdf/1702.05303v1#page=10) ·
  [Literature note](../Library/GraphMetrics/chenwangzhang2016hyperwiener.md)

## ASSUMED-UNVERIFIED

Publication priority beyond the bounded literature search remains
unverified. The general maximizing value is outside the scope of
this refutation.
