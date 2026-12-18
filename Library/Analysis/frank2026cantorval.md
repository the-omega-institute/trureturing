---
bibkey: frank2026cantorval
authors: Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang
year: 2026
title: The Cantorval structure of digit tiles
doi: 10.48550/arXiv.2612.11349
url: https://arxiv.org/abs/2612.11349v1
claim: "Conjecture 1.2 asks whether the Euclidean Hausdorff dimensions of the boundaries of the base-three digit tiles with digits {-1, 0, 3k+1} tend to one as k tends to infinity."
strata_touched:
  - D5/S3/Geometry/FrankTiles/DigitWords
  - D5/S3/Geometry/FrankTiles/ContactGraph
  - D5/S3/Geometry/FrankTiles/ContactRadius
  - D5/S3/Geometry/FrankTiles/IntegerOverlaps
  - D5/S3/Geometry/FrankTiles/OverlapCovers
  - D5/S3/Geometry/FrankTiles/PrefixGeometry
  - D5/S3/Geometry/FrankTiles/SignedContactMatrix
  - D5/S3/Geometry/FrankTiles/SignedPaths
  - D5/S3/Geometry/FrankTiles/PathMeasure
  - D5/S3/Geometry/FrankTiles/PerronComponents
  - D5/S3/Geometry/FrankTiles/BoundaryDimension
license: CC-BY-4.0
triage: anchor
---

# Boundary dimensions of base-three digit tiles

The v1 preprint was submitted on 7 December 2026. Conjecture 1.2 in §1,
repeated at the end of §4.1, states

> Let $\mathfrak{t}_k$ be the digit tile corresponding to
> $(3,\{-1,0,3k+1\})$. Then $\lim_{k\to\infty}\dim_H\partial(\mathfrak{t}_k)=1$.

The paper defines the tile in §1, equations (1)–(2), as the unique nonempty
compact attractor of the maps $x\mapsto (x+d)/3$ for the three digits. Equivalently,
writing $M=3k+1$,

$$
K_k=\left\{\sum_{j=0}^{\infty}d_j3^{-j-1}:d_j\in\{-1,0,M\}\right\}
\subseteq[-1/2,M/2].
$$

Section 3, Definition 3.2 and equation (6), defines the Mauldin–Williams
contact graph by integer overlaps and ordered digit-pair counts. Section 4.1
uses the family with positive $k$, the core size $\ell=\lfloor M/2\rfloor$,
and separate displayed matrices for even and odd $M$. For odd $M$, the
extreme overlaps at displacements $\pm(\ell+1)$ are singletons. The paper
reports numerical boundary dimensions and explicitly notes their nonmonotone
behavior. [Definition 3.2 and equation (6)](https://arxiv.org/html/2612.11349v1#S3.E6) ·
[Section 4.1](https://arxiv.org/html/2612.11349v1#S4.SS1)

## Formal correspondence and attribution

The Lean definitions `FrankAbsorption.digitValue`, `FrankContact.tile` and
`FrankContact.overlap` use the exact digits, convergent real series and
integer translates. For heights $1\le i,j\le\ell$ the entries of
`FrankContact.contact` count pairs $(a,b)\in\{-1,0,M\}^2$ with
$|3i+a-b|=j$, equivalently the paper's equation (6) by sign and digit swap.
The proof uses the entry definition uniformly in both parities, and classifies
the extreme overlaps by their actual endpoints.

`FrankContact.dimH_frontier_tendsto_one` resolves Conjecture 1.2 in the
ordinary real metric. `FrankContact.dimH_frontier_eq_contactRadius_all`
and `FrankContact.dimH_frontier_lt_one` give the exact logarithmic identity
and the strict per-tile bound. For positive $k$, the spectral radius $\rho_k$
of the folded core satisfies $2\le\rho_k<3$ and the identity is
$\dim_H\partial K_k=\log\rho_k/\log 3$. The Lean all-natural extension
also treats $k=0$ by two separate zero results, using the totalized real
logarithm at zero in the all-orders formula. [Problem dossier](../../Problems/frank-2026-digit-tile-boundary-dimension-limit.md) ·
[Formal source](../../D5/S3/Geometry/FrankTiles/BoundaryDimension.lean)

The digit-system family, contact-graph framework, logarithmic spectral
dimension calculation and conjecture are attributed to the source and its
cited literature, including Mauldin and Williams [18], Gröchenig and Haas
[9], and Keesling [12] as numbered there. The repository proof establishes
a uniform survival estimate for this family and a direct Euclidean
cylinder-mass argument on its signed paths. Its originality claim is bounded
to the explicit formal derivation and the conjecture as stated.

The source itself says Conjecture 1.2 is supported by claims in §2 of
Keesling, *The boundaries of self-similar tiles in R^n*, Topology and its
Applications 94 (1999), 195–205. The indexed results identified in issue
#45267 concern a strict boundary dimension bound and examples approaching
ambient dimension. The full examples section was unavailable, so whether it
already covers this exact family is ASSUMED-UNVERIFIED. The bounded search
record in #45267 reports no covering settlement in its arXiv, repository
registry and GitHub searches. Worldwide priority and first-proof claims
remain ASSUMED-UNVERIFIED. [Keesling DOI](https://doi.org/10.1016/S0166-8641(98)00031-5) ·
[Issue #45267](https://github.com/the-omega-institute/trureturing/issues/45267)

## Verified locator

[DOI 10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349) ·
[arXiv v1](https://arxiv.org/abs/2612.11349v1) ·
[Conjecture 1.2](https://arxiv.org/html/2612.11349v1#S1.Thmtheorem2) ·
[§4.1](https://arxiv.org/html/2612.11349v1#S4.SS1)
