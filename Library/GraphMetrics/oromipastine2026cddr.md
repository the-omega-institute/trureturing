---
bibkey: oromipastine2026cddr
authors: Agustín Oromí and Adrián Pastine
year: 2026
title: "Commutative Distance-Regularity: Algebraic Hierarchies and Cayley Graph Constructions"
doi: 10.48550/arXiv.2606.14538
url: https://arxiv.org/html/2606.14538v1
claim: "Section 9 conjectures that 1-CDDR implies CDDR for Cayley graphs over solvable groups."
strata_touched:
  - D5/S3/Combinatorics/Graph/CayleyGraphs/OromiPastineSolvableRefutation
license: citation-only
triage: anchor
---

# Commutative Distance-Regularity: Algebraic Hierarchies and Cayley Graph Constructions

## Verified locator

- Agustín Oromí and Adrián Pastine, *Commutative Distance-Regularity: Algebraic Hierarchies and Cayley Graph Constructions*, arXiv:2606.14538v1 [math.CO]. <https://arxiv.org/abs/2606.14538v1>
- [10.48550/arXiv.2606.14538](https://doi.org/10.48550/arXiv.2606.14538) · <https://arxiv.org/html/2606.14538v1>
- Cayley graph convention and generating sets. [Section 1](https://arxiv.org/html/2606.14538v1#S1.p14.1)
- Distance-degree regularity and CDDR. [Section 2, item 2](https://arxiv.org/html/2606.14538v1#S2.I1.i2.p1.1) · [Section 2, item 5](https://arxiv.org/html/2606.14538v1#S2.I1.i5.p1.1)
- The definition of $i$-CDDR, the equivalence at diameter at most three, and the nonsolvable $S_5$ example. [Definition 7.1](https://arxiv.org/html/2606.14538v1#S7.Thmtheorem1) · [Theorem 7.3](https://arxiv.org/html/2606.14538v1#S7.Thmtheorem3) · [Example 7.4](https://arxiv.org/html/2606.14538v1#S7.Thmtheorem4)
- The solvable Cayley graph conjecture. [Section 9](https://arxiv.org/html/2606.14538v1#S9.p4)

## Solvable Cayley graphs

For a finite group $G$, the paper takes an inverse-closed generating set
$S$ excluding the identity and makes $x,y$ adjacent when $yx^{-1}\in S$.
Distance-degree regularity requires that the number of vertices at any
fixed distance be the same from every vertex. The $(x,z)$ entry
of $A_iA_j$ counts the vertices at distance $i$ from $x$ and distance $j$
from $z$, using the symmetry of graph distance. Thus Definition 7.1 at
$i=1$ requires $A_1$ to commute with every distance matrix. Section 2
requires pairwise commutation for CDDR.

> We conjecture that for Cayley graphs over solvable groups, the 1-CDDR
> property might strictly imply CDDR, suggesting a structural rigidity
> imposed by the group’s subnormal series.

The diameter-four Cayley graph over $S_4\times C_4$ in the
[problem dossier](../../Problems/oromi-pastine-2026-solvable-cddr.md)
refutes this implication. The earlier $S_5$ example establishes the
separation for a nonsolvable group. [Section 9](https://arxiv.org/html/2606.14538v1#S9.p4)
