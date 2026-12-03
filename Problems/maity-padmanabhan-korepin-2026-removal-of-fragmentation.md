---
slug: maity-padmanabhan-korepin-2026-removal-of-fragmentation
bibkey: maitypadmanabhankorepin2026fragmentation
doi: null
url: https://arxiv.org/html/2611.39620v1
triage: theorem
motivation_gids:
  - D5/S3/Quantum/SpinChains/BubbleEigenstateDegeneracy
---

# Can on-site similarity remove orthogonal fragmentation?

## Problem

“Can an on-site similarity remove fragmentation altogether, even to the point that the transformed bond *-algebra acts irreducibly on the full Hilbert space?” The problem is existential in the choice of the fixed bond and on-site similarity. It uses open chains and the fixed spin inner product of equation (19). [Section V, first paragraph](https://arxiv.org/html/2611.39620v1#S5.p1) · [Equation (19)](https://arxiv.org/html/2611.39620v1#S3.E19)

## Motivation

The count of constrained bubble configurations in `BubbleEigenstateDegeneracy.result` motivates asking how an exponential sector lower bound can change under a similarity. Here sector count and sector dimension refer to orthogonal reducing subspaces for the bond algebra.

## Gap

For each open chain length $L\ge 2$, the original model must have at least $2^L$ orthogonal minimal sectors and every minimal sector must have dimension at most $2^L$. The same one-site map and the same nearest-neighbor bond must work at every length. Equality with the full matrix algebra is an exact test of the transformed model.

## Route

Take $G$ with rows $(1,1,1)$, $(0,1,0)$ and $(0,0,1)$. On the lexicographically ordered two-site basis $00,01,02,10,11,12,20,21,22$, take the real symmetric $h$ with diagonal $(1,3,7,15,1,31,63,127,255)$ and entries $-1$ at $(00,11)$ and $(11,00)$. Its remaining off-diagonal entries are zero. Put $h'=(G\otimes G)h(G^{-1}\otimes G^{-1})$. This fixes the numerical data and the acceptance conditions. [Preregistration #38281](https://github.com/the-omega-institute/trureturing/issues/38281)

Polynomial projectors for the distinct eigenvalues of $h$ supply the site-2 occupation projectors. Their joint pattern projectors are central, sum to the identity, and have ranks given by a product with factors 1 or 2. Every pattern contains a minimal reducing projection, and a minimal reducing projection lies inside one joint pattern. For $h'$, write its polynomial projectors as $P_i=v_iw_i^*$, with the $w_i$ dual to the $v_i$. Every $v_i$ has nonzero overlap with $v_0$. The products $P_i^*P_0P_0^*P_j$ recover nonzero multiples of all $w_iw_j^*$. One bond therefore supplies all one-site matrix units on its endpoints, and products of these units supply all chain matrix units.

## Falsifier

Check the two matrices entry by entry and match the tensor basis and edge order. A missing physical site, a zero overlap with $v_0$, a zero pattern projector, a sector rank above $2^L$, or a proper transformed algebra would invalidate the corresponding conclusion.

## Evidence

The Lean endpoint `D5.S3.Quantum.SpinChains.MaitySimilarity.result` gives two-sided inverses on the chain, simultaneous conjugation of each adjacent bond, the pattern and Hilbert-space cardinalities, a pairwise orthogonal family of sectors, the rank bound for every sector, the full transformed algebra and the triviality of its orthogonal reducing projections. The rank here is the dimension of the range of the projection. The algebra uses the ordinary matrix adjoint throughout. [Chain Lean source](../D5/S3/Quantum/SpinChains/MaitySimilarity.lean) · [Local Lean source](../D5/S3/Quantum/SpinChains/MaitySimilarityLocal.lean)

## Triage

The construction has largest sector fraction at most $(2/3)^L$ in the original chain and a single full-space sector after similarity. The mechanism uses a bond whose polynomial spectral projectors have overlapping right eigenvectors after similarity. The paper's square-zero obstruction applies to its own bonds. A classification of the bonds admitting complete removal and the other questions in Section V remain open here.

## ASSUMED-UNVERIFIED

The preregistration reports a literature screen of the source version, repository catalog and issue and pull request results. Coverage of citing works and MathDB is incomplete. The dossier makes no priority claim.
