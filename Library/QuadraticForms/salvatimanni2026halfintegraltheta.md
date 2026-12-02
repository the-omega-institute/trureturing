---
bibkey: salvatimanni2026halfintegraltheta
authors: Riccardo Salvati Manni
year: 2026
title: Theta Series with Half-integral Characteristics
doi: null
url: https://arxiv.org/abs/2610.06323v1
claim: Remark 8.2 asks whether a nonzero odd trace forces same-degree independence, and whether a zero trace forces individual vanishing.
strata_touched:
  - D5/S3/VertexAlgebra/Characters/LatticeDiscriminantTheta
license: citation-only
triage: anchor
---

# Odd-characteristic theta series

Both implications in Remark 8.2 have counterexamples. For the
rank-16 lattice $(D_8\oplus D_8)^+$, the genus-four neighbor difference
$D_4$ is nonzero and each of the 120 odd-characteristic series equals
$D_4/15$. The minimum squared norm of the dual of the common even
sublattice is two. This bounds the Fourier support of all level-two
translates. Taking the norm to full level and applying the optimal
genus-four slope gives the one-dimensional span. The lower-genus
slope bounds also give individual vanishing through genus three.
[Slope and norm theorems](https://arxiv.org/html/0811.2259v2#S4)
[Genus-four proof](https://github.com/the-omega-institute/trureturing-requests/issues/993#issuecomment-7296531637)

The minimum counterexample rank for the zero-trace implication is
32. A Construction A lattice from the length-32 binary self-dual
code classification has isometric even neighbors. The Weyl group
of the common even sublattice acts transitively on its full root
frames. After this reduction, a marked isometry would preserve
the distribution of common tetrad degrees on exclusive octads.
One fixed degree multiset occurs eight times in one neighbor and
zero times in the other. The odd trace vanishes in every genus.
The first nonzero genus of this witness is four. In genus three,
an exact evaluation determinant yields an injective test on the
20-dimensional odd-stabilizer invariant space. The marked
Construction A polynomial vanishes at all test points. In genus
four, a weighted sum of marked counts distinguishes a positive-
definite Gram coefficient of trace at most 16. Transitivity and
the Siegel operator give nonvanishing for every odd characteristic
from genus four onward. An independent genus-five certificate
uses a fourth-moment count of common roots paired with exclusive
norm-four vectors. The earlier rank-56 example also has isometric
even neighbors. Lean formalization remains open.
[Rank-32 proof and certificate](https://github.com/the-omega-institute/trureturing-requests/issues/993#issuecomment-7299715844)
[Rank-56 proof and certificate](https://github.com/the-omega-institute/trureturing-requests/issues/993)
[Exact first-genus proof and certificate](https://github.com/the-omega-institute/trureturing-requests/issues/993#issuecomment-7303223389)
[Genus-five coefficient proof](https://github.com/the-omega-institute/trureturing-requests/issues/993#issuecomment-7299953713)

For ranks eight and sixteen, zero odd trace in any genus forces
vanishing of every odd-characteristic series in that genus.
For isometric even neighbors, the root count of the common even
sublattice identifies the orbit of its index-two mark in either
lattice. A mark-preserving isometry exchanges the neighbors.
For different even neighbors in rank sixteen, the common root
count identifies $(D_8\oplus D_8)^+$. Its odd series vanish
through genus three and its trace is nonzero in every larger
genus.
[Low-rank proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/993#issuecomment-7298756977)

At rank twenty-four, the zero-trace implication also holds in
every genus. The four genus-three cases left open in §8.5 have
Coxeter numbers $6,10,12,18$. The odd-characteristic stabilizer
in $\operatorname{Sp}(6,\mathbf F_2)$ fixes a seven-dimensional
subspace of $M_{12}(\Gamma_3(2))$. The Witt restriction with the
odd elliptic component is injective on that subspace. Its rank
follows from Runge's theta-coordinate presentation and an exact
seven-by-seven determinant modulo $65537$. For each equal-Coxeter
pair, factorization makes this restriction zero because the
genus-one odd series vanishes. The genus-four root coefficients
distinguish all five pairs. This completes the lower bound of 32.
The cited proof includes an executable certificate and the open
formalization target.
[Restriction theorem and rank-24 proof](https://github.com/the-omega-institute/trureturing-requests/issues/993#issuecomment-7299546432)

In genus two the zero-trace implication holds through rank 48.
Each odd series vanishes on the decomposable locus, and even
weight makes its order of vanishing at least two. Division by
the Igusa cusp form $\chi_{10}$ is therefore equivariant and
holomorphic. The quotient weights $2,6,10,14$ at ranks
$24,32,40,48$ omit the standard $S_6$ representation carried by
the odd augmentation space.
[Genus-two proof](https://github.com/the-omega-institute/trureturing-requests/issues/993#issuecomment-7299800487)
