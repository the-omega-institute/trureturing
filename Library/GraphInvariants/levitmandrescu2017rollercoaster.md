---
bibkey: levitmandrescu2017rollercoaster
authors: Vadim E. Levit and Eugen Mandrescu
year: 2017
title: The Roller-Coaster Conjecture Revisited
doi: 10.1007/s00373-017-1834-z
url: https://arxiv.org/abs/1612.03736v1
claim: "Conjecture 3.1 asks whether every strict ordering of the independence-polynomial coefficients from ceiling(2 alpha/3) through alpha is realized by a 1-well-covered graph with independence number alpha."
strata_touched:
  - D5/S3/Combinatorics/Graph/Polynomials/LevitMandrescuRollerCoaster
license: citation-only
triage: anchor
---

# The 1-well-covered Roller-Coaster conjecture

## Verified locator

Graphs and Combinatorics 33 (2017), 1499–1508. DOI 10.1007/s00373-017-1834-z.

The numbering follows arXiv:1612.03736v1. Page 2 requires a 1-well-covered
graph to have at least two vertices, to be well-covered, and to remain
well-covered after each one-vertex deletion. Conjecture 3.1 on page 7
includes the coefficient at the ceiling of two thirds of the independence
number and leaves the order of the graph existential. Theorem 2.7 on page 5
characterizes 1-well-covered corona products with nonempty attached graphs.
Each attached graph must be complete, of order at least two at non-isolated
base vertices and of any positive order at isolated base vertices. Theorem
2.8 on page 6 gives the corona independence-polynomial identity
$I(H\circ Y;x)=I(Y;x)^{|V(H)|}I(H;x/I(Y;x))$ for a uniform attached graph $Y$.
The resolution in `LevitMandrescuRollerCoaster.result` uses a separate
lexicographic $K_2$ dilation of a well-covered graph $G$, replacing each
vertex with a two-vertex clique. Its proof gives $I(G[K_2];x)=I(G;2x)$
by counting the $2^i$ lifts of each independent set of size $i$, and proves
well-coveredness after any one-vertex deletion independently of the corona
theorems. [Author's version](https://arxiv.org/abs/1612.03736v1) · [Definition, p. 2](https://arxiv.org/pdf/1612.03736v1#page=2) · [Theorem 2.7, p. 5](https://arxiv.org/pdf/1612.03736v1#page=5) · [Theorem 2.8, p. 6](https://arxiv.org/pdf/1612.03736v1#page=6) · [Conjecture, p. 7](https://arxiv.org/pdf/1612.03736v1#page=7)
