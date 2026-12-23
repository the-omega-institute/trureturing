---
bibkey: aceskalortrippergerwilcher2026minimality
authors: Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher
year: 2026
title: Questions of minimality for DDMOGs and cycle ornaments
doi: 10.48550/arXiv.2611.10196
url: https://arxiv.org/abs/2611.10196v1
claim: "Question 1.15 asks for the connected minimum arc count by order and when that minimum differs from MS(n). Theorem 1.14 and Table 2 give MS(24) = 36 for the class with no isolated vertices."
strata_touched:
  - D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest11
  - D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest12
  - D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest24
  - D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest25
license: citation-only
triage: anchor
---

## Verified locator

DOI: 10.48550/arXiv.2611.10196

Source: https://arxiv.org/abs/2611.10196v1

## Source locators

The first version is dated 6 November 2026. Section 1.1 deals with finite
simple graphs and their orientations. Definition 1.1 defines vertex weight as the
incoming label sum minus the outgoing label sum. Definition 1.2 uses a bijection
onto the positive labels from $1$ through $n$ and a common weight. Lemma 1.3
gives the local degree restriction for DDMOGs with no isolated vertices. The
paper calls this class nontrivial. [arXiv:2611.10196v1](https://arxiv.org/html/2611.10196v1)

Definition 1.13 defines minimal sparsity and $MS(n)$ within that class.
Theorem 1.14 and Table 2 give $MS(24)=36$. Question 1.15 asks:

> Given any positive integer $n$, how many arcs must a connected minimal sparsity DDMOG have? Moreover, for which $n$ does this number of arcs differ from $MS(n)$?

The [paragraph immediately preceding Question 1.15](https://arxiv.org/html/2611.10196v1#S1.SS2.p8)
reports connected attaining examples for orders 13 through 23. The authors
report finding none at orders 11 and 12. The degree-sum argument in Lemma 3.1 gives $3n\le 2m$ for $m$ arcs.
The same lemma gives a further obstruction for orders congruent to 2 modulo 4.
[Original version](https://arxiv.org/html/2611.10196v1)

## Formal use

The order-24 settlement combines the degree-sum inequality with a connected
36-arc certificate. Multiplying each vertex weight by its label cancels the sum
over the entire digraph by endpoint products. Positivity forces the common
weight to be zero. Balance and injectivity then give degree at least three at
every positive-degree vertex. Handshaking yields the bound and characterizes
equality by degree three everywhere. At order 24, the certificate uses labels
$i+1$ for indices $0\le i<24$ and a spanning tree of the underlying graph.
Thus the connected minimum agrees with the published $MS(24)$. The discussion
of other orders remains the scope of the original question. [Preregistration #39745](https://github.com/the-omega-institute/trureturing/issues/39745)

The order-12 settlement reuses zero weight, the underlying adjacency
characterization, and the degree-sum inequality with its cubic equality
criterion from the order-24 development. The criterion reduces the exclusion
of smaller connected examples to the cubic case at 18 arcs. A complete finite
search gives 24 symmetric assignments of additive triples, each with a proper
adjacency-closed set containing label 1. A connected 19-arc certificate
attains the minimum. Theorem 1.14 and Table 2 give $MS(12)=18$ for DDMOGs
with no isolated vertices, so the gap is one. If connectedness is dropped
and isolated vertices are allowed, the edgeless digraph with labels $1$
through $12$ has weight zero at every vertex and attains the minimum of zero
arcs. [Preregistration #39805](https://github.com/the-omega-institute/trureturing/issues/39805)

The order-11 settlement of Question 1.15 uses the degree-sum bound and
pointwise degree restriction to reduce a smaller connected example to 17
arcs with a unique degree-four vertex. After relabeling, a complete enumeration
of balanced skew-symmetric signed rows yields 104 assignments. Each has a
proper adjacency-closed set containing label 1, which rules out connectedness.
An explicit connected 18-arc orientation attains the minimum. Theorem 1.14
and Table 2 give $MS(11)=17$ for DDMOGs with no isolated vertices, so the
gap is one. [Source, p. 5](https://arxiv.org/pdf/2611.10196v1#page=5) ·
[Preregistration #39847](https://github.com/the-omega-institute/trureturing/issues/39847)

The order-11 literature screen recorded on 4 December 2026 checked the
preprint and related DDMOG papers, citation indexes and the authors' example
data. It found no earlier exact connected minimum for order 11. Priority
beyond the checked sources remains `ASSUMED-UNVERIFIED`.

The order-25 settlement applies the same degree-sum bound to get
$75 \le 2m$, then attains 38 arcs with a connected orientation and an explicit
spanning tree. Theorem 1.14 and Table 2 give $MS(25)=38$ for DDMOGs with no
isolated vertices. The authors' order-25 companion example has component
orders 6, 6 and 13. [Issue #39965](https://github.com/the-omega-institute/trureturing/issues/39965) · [Pinned companion example](https://github.com/zachwilcher/DDMOG/blob/e087045a726b8e760dac7307a3e762d79c3ddc34/graphs/sparsest_ddmogs/order_25_ddmog_not_connected.txt)
