---
bibkey: backman2019geometric
authors: Spencer Backman, Matthew Baker, and Chi Ho Yuen
year: 2019
title: "Geometric bijections for regular matroids, zonotopes, and Ehrhart theory"
doi: 10.1017/fms.2019.40
url: https://arxiv.org/abs/1701.01051v3
claim: Proposition 4.1.3 identifies the lattice points of a totally unimodular column zonotope with discrete orientation classes modulo circuit reversals.
strata_touched:
  - D5/S3/Combinatorics/Geometry/Ehrhart/JiangZhouProblemTwo.nat_mem_zonotope_iff
license: citation-only
triage: anchor
---

# Lattice points of a graphical zonotope

Proposition 4.1.3 takes a totally unimodular representation of a regular
matroid and sends each discrete orientation to the sum of the columns
selected by its positive signs. The map induces a bijection from
orientations modulo circuit reversals to the lattice points of the column
zonotope. [Proposition 4.1.3, p. 21 of v3](https://arxiv.org/pdf/1701.01051v3#page=21)

For a graph, orient every edge from a chosen tail $u$ to head $v$. Its
signed incidence column is $e_v-e_u$. To use a full-row-rank representation,
omit one vertex row per connected component. The omitted coordinate is
recovered as the negative sum of the remaining coordinates in its
component, so row deletion preserves the lattice in the column span.
In full vertex coordinates, translate each segment $[0,e_v-e_u]$ by
$e_u$ to obtain $[e_u,e_v]$. The sum of the translations is integral.
The column choices $0$ and $e_v-e_u$ become the two endpoint contributions,
so the lattice points of the endpoint-segment sum are exactly the distinct
endpoint-assignment vectors. The Lean proof derives this support
correspondence by Hall matching.

## Verified locator

The version of record appeared in *Forum of Mathematics, Sigma* in 2019.
[DOI 10.1017/fms.2019.40](https://doi.org/10.1017/fms.2019.40) · [Versioned preprint](https://arxiv.org/abs/1701.01051v3)
