---
bibkey: codydetore2026metricperfection
authors: Brent Cody and Rose Detore
year: 2026
title: Metric general position extensions of classical graph invariants and perfection
doi: 10.48550/arXiv.2601.04351
url: https://arxiv.org/html/2601.04351v2
claim: "Question 6.6 asks which graphs are (3,2)-perfect. Question 6.7 asks whether every finite tree is k,d-perfect for all parameters in Definition 3.1."
strata_touched:
  - D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion66
  - D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion67Refutation
license: citation-only
triage: anchor
---

# Metric general position and graph perfection

## Verified locator

- Brent Cody and Rose Detore, *Metric general position extensions of classical graph invariants and perfection*, arXiv:2601.04351v2 [math.CO], revised 27 August 2026.
- DOI: 10.48550/arXiv.2601.04351
- Version 2 paper <https://arxiv.org/html/2601.04351v2>
- Definition 1.1, PDF page 2 <https://arxiv.org/html/2601.04351v2#S1.Thmtheorem1>
- Definition 3.1, PDF page 8 <https://arxiv.org/html/2601.04351v2#S3.Thmtheorem1>
- Question 6.6: https://arxiv.org/html/2601.04351v2#S6.Thmtheorem6
- Question 6.7, PDF page 21: https://arxiv.org/html/2601.04351v2#S6.Thmtheorem7
- The [arXiv version record](https://arxiv.org/abs/2601.04351v2) supplies the arXiv-issued DOI and lists no journal reference.

## Definitions

In [Definition 1.1](https://arxiv.org/html/2601.04351v2#S1.Thmtheorem1) (PDF page 2), a
$k,d$-clique is a vertex set whose every $k$-element subset lies on some
shortest path with at most $d$ edges. A proper $c$-coloring uses a positive
number $c$ of available colors and puts fewer than $k$ vertices of any
one color on every such path. The clique and chromatic numbers of a finite
graph are respectively the greatest attainable clique cardinality and the
least admissible color count.

[Definition 3.1](https://arxiv.org/html/2601.04351v2#S3.Thmtheorem1) (PDF page 8) takes
positive integers $k,d$ with $2 \le k \le d+1$. It requires the chromatic
number of every induced subgraph $H$ to equal the ceiling of its clique
number divided by $k-1$. Both invariants use shortest paths in $H$.

## Question 6.6

The $(3,2)$-perfect graphs are precisely the graphs with a two-label
coloring in which each monochromatic connected component is a clique.
The characterization holds on arbitrary vertex types, both when the
equality is tested on every nonempty induced subgraph and when it is
tested on every induced subgraph with chromatic number zero on the
empty graph. With positive palettes required on every induced subgraph,
the empty induced graph has clique number zero and least palette one,
so no graph satisfies that reading.

## Question 6.7

> Are all finite trees $k,d$-perfect for all positive integers $k,d$?

The formalized claim tests the equality on every nonempty induced subgraph,
with parameters in the range of Definition 3.1.

Take four paths of length four with one common endpoint and no other common
vertices. The resulting 17-vertex tree has $(4,8)$-clique number nine and
$(4,8)$-chromatic number four. The clique bound gives $\lceil 9/3 \rceil=3$ on the
entire tree, viewed as an induced subgraph by the identity embedding. Its
hub witnesses nonemptiness, and $(4,8)$ lies in the range of Definition 3.1.
