---
bibkey: felsner2026navigating
authors: Stefan Felsner, Jędrzej Hodor, Giacomo Ortali, Alexander Wolff
year: 2026
title: Navigating Posets with Few Maps
doi: 10.48550/arXiv.2605.20877
url: https://arxiv.org/html/2605.20877v3#S6.I1.i2
claim: Section 6 item 2 asks whether atlas thickness is bounded by a function of order dimension for finite posets.
strata_touched:
  - D5/S3/Combinatorics/SweepDimension/FiniteDilworth
license: citation-only
triage: anchor
---

# Navigating Posets with Few Maps

## Verified locator

[arXiv DOI 10.48550/arXiv.2605.20877](https://doi.org/10.48550/arXiv.2605.20877) ·
[Version 3, §6 item 2](https://arxiv.org/html/2605.20877v3#S6.I1.i2)

Section 1 defines a plane map as an injection into $\mathbb R^2$. The map
is tight at $x$ if its weak coordinatewise upper quadrant at $x$ picks out
exactly the upper set of $x$ in the entire poset. Theorem 1 bounds order
dimension by twice atlas thickness and uses Dilworth's theorem for its upper
bound on atlas thickness in terms of width. Section 6 item 2 asks for the
other functional bound, from dimension to atlas thickness.
[Definitions](https://arxiv.org/html/2605.20877v3#S1) ·
[Theorem 1](https://arxiv.org/html/2605.20877v3#Thmtheorem1)

## Fishburn's partition thickness

Peter C. Fishburn, *Thicknesses of Ordered Sets*, *SIAM Journal on Discrete
Mathematics* **3**(4) (1990), 489–501, defines thickness as the minimum size
of a partition into induced subposets of dimension at most two. His abstract
states that finite posets of dimension three have arbitrarily large
partition thickness. [Publisher DOI 10.1137/0403042](https://doi.org/10.1137/0403042) ·
[Bibliographic record and publisher-supplied abstract](https://api.crossref.org/works/10.1137/0403042)

Write $t_{\mathrm{part}}(P)$ for Fishburn's parameter and $\operatorname{at}(P)$
for atlas thickness. In any chart, the set $T$ of tight elements induces a
poset of dimension at most two. For $x,y\in T$, tightness at $x$ identifies
$x\le_P y$ with dominance between their images. The two coordinates give a
realizer by sorting ties on each axis increasingly by the other coordinate.
Assign each element to one chart on which it is tight. Each nonempty
assigned part is an induced subposet of that chart's $T$, proving
$t_{\mathrm{part}}(P)\le\operatorname{at}(P)$. Fishburn's result therefore
already implies unbounded atlas thickness at dimension three.

An induced partition part only records comparisons within the part. A chart
must answer successor queries for a tight element against every element of
$P$, including elements assigned to other charts. The standard example
$S_6$ has partition thickness two because its lower and upper antichains
give two parts and its dimension is six. Its atlas thickness is three by the
paper's Theorem 2, whose proof uses $S_{2n}$ for each $n$.
[Theorem 2 and its witness](https://arxiv.org/html/2605.20877v3#Thmtheorem18)

## Scope of the quantitative construction

The paper's Lemma 3.16 excludes three tight lower elements in one chart
of $S_3$. The word construction applies this obstruction at every prefix
of $S_3^{\mathrm{lex}\,m}$ and gives the explicit bound
$\operatorname{at}(S_3^{\mathrm{lex}\,m})\ge\lceil(3/2)^m\rceil$ at dimension
three for $m\ge1$. The Fishburn attribution rests on the bibliographic record
and abstract. The full text and priority of the specific word family and
bound are unverified.
[Lemma 3.16](https://arxiv.org/html/2605.20877v3#Thmtheorem16) ·
[Problem dossier and proof](../../Problems/felsner-hodor-ortali-wolff-2026-atlas-thickness.md)
