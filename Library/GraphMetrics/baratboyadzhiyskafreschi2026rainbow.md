---
bibkey: baratboyadzhiyskafreschi2026rainbow
authors: János Barát, Simona Boyadzhiyska and Andrea Freschi
year: 2026
title: Rainbow connecting 2-colorings of super-Dirac graphs
doi: 10.48550/arXiv.2609.11437
url: https://arxiv.org/abs/2609.11437v1
claim: Question 6.7 asks whether a constant minimum-degree surplus above half the vertex count guarantees a generator-based rc2-coloring for circulant or Cayley graphs.
strata_touched:
  - D5/S3/Combinatorics/Graph/CayleyColoring/BaratBoyadzhiyskaFreschiQuestion67Refutation
license: citation-only
triage: anchor
---

# Rainbow connecting 2-colorings of super-Dirac graphs

## Verified locator

János Barát, Simona Boyadzhiyska and Andrea Freschi, arXiv:2609.11437v1
(math.CO, submitted 10 September 2026). The versioned PDF has SHA-256
`d5eeb833618858c7c3e7dcda94c25c9ed89c03296f9c6ffe04d91d2e13595209`.
[DOI](https://doi.org/10.48550/arXiv.2609.11437) ·
[arXiv v1 record](https://arxiv.org/abs/2609.11437v1)
The introduction and Remark 1.2 on page 2 identify an rc2-coloring with
a two-edge-coloring for which each distinct nonadjacent pair has a
two-edge path of opposite colors. Adjacent endpoints already have a
one-edge rainbow path. [Remark 1.2](https://arxiv.org/pdf/2609.11437v1#page=2)

Section 6, page 11, defines a generator-based coloring by “assigning the
same color to all edges corresponding to the same generator.” The
paragraph discusses the two antipodes in a cyclic example and motivates
increasing minimum degree by a constant.
[Definition](https://arxiv.org/pdf/2609.11437v1#page=11)

Question 6.7, page 12, reads:

> Does every circulant (or Cayley) graph G of minimum degree v(G)/2 + C for
> some constant C have a generator-based rc2-coloring?

The general Cayley alternative is interpreted on a fixed finite group
and inverse-closed generating set. The standard undirected edge relation
is represented by Mathlib's `SimpleGraph.addCayley`. A symmetric color
function on adjacent ordered pairs is constant along all translates of
each generator. [Question 6.7](https://arxiv.org/pdf/2609.11437v1#page=12) ·
[Versioned HTML](https://arxiv.org/html/2609.11437v1#S6.Thmthm7)

## Bounded literature and ownership screen

The preregistration's source search covered the arXiv API for
“generator-based rainbow coloring” and “Cayley rainbow connection” and
Crossref for the title and related terminology. Repository issue, pull
request and mathematical source searches used the arXiv identifier,
author names and generator-based rainbow terminology. The screen
located the published question and earlier work on unrestricted
rainbow connection, with no prior exact settlement in the searched
scope. Some broad discovery services were rate-limited. Priority beyond
this scope remains unverified.
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/46328) ·
[Crossref query](https://api.crossref.org/works?query.bibliographic=generator%20based%20coloring%20rainbow%20Cayley%20graphs)

Hengzhe Li, Xueliang Li and Sujuan Liu, *The (strong) rainbow connection
numbers of Cayley graphs of Abelian groups*, arXiv:1011.0827v3, Theorem 2,
page 4, construct rainbow colorings by
assigning multiple colors along the cycles associated with one
generator. That construction does not give the generator-based
condition of Question 6.7.
[Earlier paper](https://arxiv.org/abs/1011.0827v3) ·
[Journal DOI](https://doi.org/10.1016/j.camwa.2011.09.056)

The general fixed-presentation Cayley alternative has the obstruction
described in the [problem dossier](../../Problems/barat-boyadzhiyska-freschi-2026-cayley-rainbow.md).
