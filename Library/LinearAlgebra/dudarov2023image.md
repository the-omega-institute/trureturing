---
bibkey: dudarov2023image
authors: William Dudarov, Noah Feinberg, Raymond Guo, Ansel Goh, Andrea Ottolini, Alicia Stepin, Raghavendra Tripathi, Joia Zhang
year: 2023
title: On the image of graph distance matrices
doi: 10.48550/arXiv.2307.04740
url: https://arxiv.org/abs/2307.04740v1
claim: The unnumbered problem in §2.3 asks for a diameter-dependent lower bound on the coordinate sum of a unit distance Perron vector divided by the graph order.
strata_touched:
  - D5/S3/Combinatorics/SpectralGraph/PerronDiameter/CoordinateBounds
  - D5/S3/Combinatorics/SpectralGraph/PerronDiameter/GraphEstimate
  - D5/S3/Combinatorics/SpectralGraph/PerronDiameter/PrintedNormalization
license: citation-only
triage: anchor
---

# On the image of graph distance matrices

## Verified locator

[DOI](https://doi.org/10.48550/arXiv.2307.04740) · [Version 1](https://arxiv.org/abs/2307.04740v1)

Section 2.3, pp. 5–6 of arXiv:2307.04740v1, defines a distance matrix for
finitely many distinct points in a metric space. For graphs it uses the
shortest-path metric. The section takes the Perron eigenvector $v$ with
nonnegative coordinates and unit Euclidean norm.
Write $n=|V|$, $d=\operatorname{diam}(G)$ and $S=\langle v,\mathbf 1\rangle$.
[Section 2.3](https://arxiv.org/html/2307.04740v1#S2.SS3) · [Versioned PDF](https://arxiv.org/pdf/2307.04740v1#page=5)

- Theorem 10, p. 5, gives $S/\sqrt n\to 1/\sqrt 2$ for the stated sequence
  of comet graphs. [Theorem 10](https://arxiv.org/html/2307.04740v1#Thmtheorem10)
- Theorem 11, p. 5, gives $S/\sqrt n\ge 4/(3\sqrt 2)$ at diameter two.
  [Theorem 11](https://arxiv.org/html/2307.04740v1#Thmtheorem11)
- The unnumbered problem, p. 6, displays $S/n\ge (1+f(d))/\sqrt 2$ for
  some $f$ with $f(d)\to0$. The display explicitly uses $n$.
  [Printed page](https://arxiv.org/pdf/2307.04740v1#page=6) · [HTML display](https://arxiv.org/html/2307.04740v1#S2.Ex10)

## Formal correspondence

`PrintedNormalization.result` refutes the printed $S/n$ assertion for
real-valued $f$ of either sign. Its §3.2 `escape-witness` basis is the
preregistered path construction with a unit Perron pair and the conflicting
coordinate-sum estimates.
It uses the frozen `CographDistanceCotree.distanceMatrix` on the native
vertex type and `OmegaMath.Combinatorics.Graph.GraphDistance.pathGraph_dist`
to bound the path diameter from below by its endpoint distance. Along these
paths, $S/n\le 1/\sqrt n\to0$.
[Printed refutation](../../D5/S3/Combinatorics/SpectralGraph/PerronDiameter/PrintedNormalization.lean#L112)

For the square-root normalization, the estimate $2dS^2\ge(d+1)n+d-1$ for
$d\ge1$ comes from summing products of the two coordinate gaps. This is the
§3.2 `escape-witness` for the positive estimate. The public theorem
`GraphEstimate.distance_eigenvector_positive_vanishing_correction` combines
positivity of $f$ at every natural diameter, $f(d)\to0$ and the bound
$S/\sqrt n\ge(1+f(d))/\sqrt2$ for every nonnegative unit distance eigenvector
of a finite connected simple graph. Here $f(d)=\sqrt{1+1/d}-1$ for $d\ge1$
and $f(0)=\sqrt2-1$, with equality in the bound at diameter zero. Theorem 11
supplies the stronger diameter-two bound.
[Graph estimate](../../D5/S3/Combinatorics/SpectralGraph/PerronDiameter/GraphEstimate.lean#L139) · [Problem dossier](../../Problems/dudarov-et-al-2023-perron-diameter-normalization.md)
