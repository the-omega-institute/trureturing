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
The Lean declaration uses the same factor for the representative
monomial at each degree at most the target order.
[Published paper, pp. 7–8](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v29i1p28/pdf#page=7)

Section 9.1 of the preprint discusses the complete-target basis and asks
about fixed noncomplete targets. [Preprint, §9.1](https://arxiv.org/pdf/2011.06063v2#page=35)
