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

Section 2.3, pp. 5–6 of arXiv:2307.04740v1, uses the shortest-path distance
matrix of a finite connected simple graph. The section fixes the nonnegative
sign of the Perron eigenvector $v$ and normalizes it to unit Euclidean norm.
Write $n=|V|$, $d=\operatorname{diam}(G)$ and $S=\langle v,\mathbf 1\rangle$.
[Versioned PDF](https://arxiv.org/pdf/2307.04740v1#page=5)

- Theorem 10, p. 5, gives $S/\sqrt n\to 1/\sqrt 2$ for the stated sequence
  of comet graphs. [Theorem 10](https://arxiv.org/html/2307.04740v1#Thmtheorem10)
- Theorem 11, p. 5, gives $S/\sqrt n\ge 4/(3\sqrt 2)$ at diameter two.
  [Theorem 11](https://arxiv.org/html/2307.04740v1#Thmtheorem11)
- The unnumbered problem, p. 6, displays $S/n\ge (1+f(d))/\sqrt 2$ for
  some $f$ with $f(d)\to0$. The display explicitly uses $n$.
  [Printed page](https://arxiv.org/pdf/2307.04740v1#page=6) · [HTML display](https://arxiv.org/html/2307.04740v1#S2.Ex10)

Paths of growing diameter force $S/n\to0$, refuting the printed assertion
even for real-valued $f$ of unrestricted sign. With the square-root
normalization suggested by Theorems 10 and 11, the estimate
$2dS^2\ge(d+1)n+d-1$ for $d\ge1$ gives the positive correction
$f(d)=\sqrt{1+1/d}-1$. Theorem 11 supplies the stronger diameter-two bound.
The quantified statements and proofs are in the
[problem dossier](../../Problems/dudarov-et-al-2023-perron-diameter-normalization.md).
