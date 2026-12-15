---
bibkey: basicpotocnik2026twoedgeorbits
authors: Nino Bašić; Primož Potočnik
year: 2026
title: Connectivity of graphs with two edge orbits
doi: 10.48550/arXiv.2612.18646
url: https://arxiv.org/abs/2612.18646v1
claim: For a connected regular graph with at most two edge orbits and connectivity below its valency, Theorem 2 gives a least-prime-divisor lower bound in Case I. Section 6 asks whether shape L attains the bound.
strata_touched:
  - D5/S3/Combinatorics/Graph/VertexConnectivity/Fragments
  - D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeL
license: citation-only
triage: anchor
---

# Connectivity of graphs with two edge orbits

## Verified locator

The versioned paper identifies shape (L) in Lemma 7 and asks the
attainment question in §6, printed page 15. [DOI 10.48550/arXiv.2612.18646](https://doi.org/10.48550/arXiv.2612.18646) ·
[arXiv v1](https://arxiv.org/abs/2612.18646v1)

Lemma 7 defines shape (L) for the full automorphism group. The two vertex orbits
are U and W. One nonempty orbit of unordered edges lies inside U and the other
joins U to W. Both versions of shape (L), distinguished by whether an
automorphism reverses an internal edge, have these properties.

Lemmas 12–14 and Corollary 15 give the fragment properties used in Theorem 2.
Lemma 13 cites Proposition 2.2 of Bill Jackson and Tibor Jordán,
*Independence free graphs and vertex connectivity augmentation*, for vertex
boundary submodularity. [Jackson–Jordán](https://doi.org/10.1016/j.jctb.2004.01.004)

For atom containment and its consequences, the paper cites Theorem 1 and
Lemma 3.5 of Mark E. Watkins, *Connectivity of transitive graphs*, and Satz 1
and Korollar 1 of Wolfgang Mader, *Eine Eigenschaft der Atome endlicher
Graphen*. It also gives Mader's *Über den Zusammenhang symmetrischer Graphen*,
Lemma 1, as a parallel reference. [Watkins](https://doi.org/10.1016/S0021-9800(70)80005-9) ·
[Mader, Atome](https://doi.org/10.1007/BF01222585) ·
[Mader, Zusammenhang](https://doi.org/10.1007/BF01220924)

Theorem 2, Case I, uses edge transitivity across the vertex orbits to
partition each neighborhood in W into equally sized intersections with atoms
and to count the edges crossing an atom boundary. Corollary 3 gives
connectivity equal to the degree for shape (L) at prime degree whenever
such a graph exists. The regular hub graphs of §5.2, Proposition 16,
realize every proper divisor $q\geq2$ of the degree in shape (P) and prove
Theorem 4(i). Taking $q=p(d)$ attains the least prime divisor at composite
degree. Section 5.1 gives irregular windmills with vertex connectivity one.
[Proposition 16](https://arxiv.org/html/2612.18646v1#Thmtheorem16) · [Theorem 4(i)](https://arxiv.org/html/2612.18646v1#Thmtheorem4) · [Windmills](https://arxiv.org/html/2612.18646v1#S5.SS1)

Section 6, printed page 15, asks:

> We do not know whether the bound p(d) can be attained by a graph of shape (L).
> It may thus be worth determining the smallest possible vertex-connectivity
> of a d-valent graph of shape (L).

[Versioned question](https://arxiv.org/html/2612.18646v1#S6.p2.1)

The shared-neighbor obstruction to equality and the sharp degree-four
construction are repository results. [Preregistration #44420](https://github.com/the-omega-institute/trureturing/issues/44420)
