---
bibkey: eagles2022hchromatic
authors: Nancy Mae Eagles, Angèle M. Foley, Alice Huang, Elene Karangozishvili, and Annan Yu
year: 2022
title: H-Chromatic Symmetric Functions
doi: 10.37236/10011
url: https://doi.org/10.37236/10011
claim: Lemma 2 and Definition 3 express ordinary monomial coefficients by homomorphism fiber counts and factorials of exponent multiplicities.
strata_touched:
  - D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning
  - D5/S3/Combinatorics/Graph/Chromatic/EaglesStar
license: citation-only
triage: anchor
---

# Eagles et al. on the fiber coefficient formula

## Verified locator

DOI: https://doi.org/10.37236/10011

The published article is *The Electronic Journal of Combinatorics* **29**(1),
P1.28 (2022). Lemma 2 and Definition 3 are on pp. 7–8 of the published PDF.
[Published PDF](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v29i1p28/pdf#page=7)

Lemma 2 and Definition 3 of the published paper give the coefficient
of each distinct monomial of partition type $\mu$ as the count of
homomorphisms with fiber type $\mu$ times
$(m-\ell(\mu))!\prod_{j\ge1}r_j(\mu)!$ for an $m$-vertex target.
The first factorial corresponds to exponent zero. The other factors
correspond to the multiplicities $r_j(\mu)$ of the positive exponents.
The Lean declaration uses this factor for the representative monomial
whenever $\ell(\mu)\le m$, at any source degree.
Partitions of length greater than $m$ have zero monomial coefficient in
the lift.
[Published paper, pp. 7–8](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v29i1p28/pdf#page=7)

Section 9.1 of the preprint discusses the complete-target basis and asks
about fixed noncomplete targets. [Preprint, §9.1](https://arxiv.org/pdf/2011.06063v2#page=35)

## Star targets

Conjecture 79 (journal p. 38, Conjecture 9.6 in arXiv v2) asserts
$p$-monotonicity of $\omega(X_G^{S_{n+1}})$ for every $G$ and every
$n\ge1$, so the target has $L=n+1\ge2$ vertices. Proposition 80
(journal p. 38, Proposition 9.7 in arXiv v2) gives the connected
bipartite expansion under $n\ge k_1$ and $n\ge k_2$, where
$k_1,k_2$ are the two side sizes.
The subsequent paragraph discusses the large-target sign under a
componentwise parity condition.
[Journal, p. 38](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v29i1p28/pdf#page=38) ·
[Preprint, §9.4](https://arxiv.org/pdf/2011.06063v2#page=36)

Lin–Pierson §3.1 treats $n\ge\sum_i\max(|A_i|,|B_i|)$ for bipartite
sources with an edge, where $A_i,B_i$ are the component sides.
The written solution applies the ordinary monomial length cutoff
from Lemma 2 to stars below this threshold. It computes the power-sum coefficients by partition refinement.
`EaglesStar.chromatic_at_target` identifies the specialization with the
original labeling sum. `EaglesStar.starPowerCoeff_expansion` and
`EaglesStar.starPowerCoeff_unique` give the unique rational coordinates.
`EaglesStar.edge_star_corrected` gives the bipartite sign formula, and
`EaglesStar.eagles_conjecture79` proves the common weak sign across all
partitions for each source and star.
[Catalogued problem](../../Problems/eagles-et-al-2022-star-p-monotonicity.md) ·
[Formal theorem](../../Blueprint/D5/S3/Combinatorics/Graph/Chromatic/EaglesStar.md#eagles-conjecture79) ·
[Lin–Pierson, §3.1](https://arxiv.org/pdf/2511.08665v1#page=18) ·
[Published proof](https://github.com/the-omega-institute/trureturing/issues/37466#issuecomment-7309542985) ·
[Registration](https://github.com/the-omega-institute/trureturing/issues/37466#issuecomment-7308808030)
