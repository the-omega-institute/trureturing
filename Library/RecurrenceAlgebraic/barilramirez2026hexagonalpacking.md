---
bibkey: barilramirez2026hexagonalpacking
authors: Jean-Luc Baril, José L. Ramírez
year: 2026
title: "Enumeration of paths in a hexagonal circle packing"
doi: 10.1016/j.disc.2026.115194
url: https://jl.baril.u-bourgogne.fr/hexagonal.pdf
claim: "Section 5 counts packing paths by width and kissing number and asks for a direct interpretation of the large Schröder coefficient relation."
strata_touched:
  - D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk
  - D5/S3/Combinatorics/HexagonalCirclePacking/ContactGeometry
  - D5/S3/Combinatorics/HexagonalCirclePacking/BarilRamirez
license: citation-only
triage: anchor
---

# Baril and Ramírez on hexagonal circle-packing paths

## Verified locator

Discrete Mathematics 349 (2026), article 115194. The oriented arcs and
kissing number are on page 2 of both editions. Equations (7)–(8) give
the first-return decomposition and yield the width-four term
2x⁴y. The question follows Corollary 11 in §5.
[Journal DOI](https://doi.org/10.1016/j.disc.2026.115194) ·
[Journal PDF](https://jl.baril.u-bourgogne.fr/hexagonal.pdf) ·
[arXiv v1](https://arxiv.org/abs/2511.13446v1)

## Source conventions

The coordinate ID (x,t) maps to the real point (x,√3 t). The centre IDs
are (2 + 4m + 2k, 2k) for integers m and k. The following offsets are from
the arc's owning centre. Traversal is always from left to right.

| Arc | Semicircle | Start | Finish | Change | Ports |
| --- | --- | --- | --- | --- | --- |
| U | upper | (−2, 0) | (−1, 1) | (1, 1) | X → L |
| F | upper | (−1, 1) | (1, 1) | (2, 0) | L → R |
| D | upper | (1, 1) | (2, 0) | (1, −1) | R → X |
| Ū | lower | (1, −1) | (2, 0) | (1, 1) | L → X |
| F̄ | lower | (−1, −1) | (1, −1) | (2, 0) | R → L |
| D̄ | lower | (−2, 0) | (−1, −1) | (1, −1) | X → R |

Both editions say every diagonal increases height by one. In the diagrams
and the first returns of equations (7)–(8), D and D̄ descend by one and
U and Ū rise by one. The formal model follows these signed changes.
One unit of height is √3 in real coordinates.
[Journal p. 2](https://jl.baril.u-bourgogne.fr/hexagonal.pdf#page=2) ·
[arXiv v1 p. 2](https://arxiv.org/pdf/2511.13446v1#page=2)

Both editions define the statistic in prose as the number of circles
below the path that touch it. The phrases leave the vertical-slice
and exterior-endpoint conventions implicit. The model requires the entire closed horizontal projection of the disk
to fit in the path interval, every disk slice over the graph to lie
weakly below it, and a common boundary point. For nonempty axis-to-axis
walks with the other contact conditions fixed, Lean proves that positive
horizontal overlap suffices in place of full projection containment. Figure 8 depicts below-path disks
without exterior endpoint-only disks. Counting those exterior disks
would also change the two width-four grades from the one indicated by
2x⁴y. Interior vertex tangencies count, with each disk counted once.
[Journal pp. 15–16](https://jl.baril.u-bourgogne.fr/hexagonal.pdf#page=15) ·
[arXiv v1 p. 19](https://arxiv.org/pdf/2511.13446v1#page=19) ·
[Registered interpretation](https://github.com/the-omega-institute/trureturing/issues/45931)

## Coefficient relation

Schröder semilength is half the horizontal displacement, equivalently
the number of up steps plus horizontal steps. This is the grading in
the printed series R(y) and Catalan formula, even though the surrounding
prose says “n steps.” Both editions print A(1,y) = (1 − y)(R(y) − 1)/y,
whose right-hand side has constant coefficient 2. Substituting the
displayed closed forms gives A(1,y) = (1 − y)(R(y) − 1)/(2y), with
constant coefficient 1. The printed coefficient identity at n ≥ 1,
2[yⁿ]A(1,y) = rₙ₊₁ − rₙ, agrees with the corrected series.
[Journal p. 16](https://jl.baril.u-bourgogne.fr/hexagonal.pdf#page=16) ·
[arXiv v1 p. 20](https://arxiv.org/pdf/2511.13446v1#page=20)
