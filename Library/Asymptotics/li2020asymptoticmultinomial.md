---
bibkey: li2020asymptoticmultinomial
authors: Jiyou Li
year: 2020
title: "Asymptotic Estimate for the Multinomial Coefficients"
doi: null
url: https://cs.uwaterloo.ca/journals/JIS/VOL23/Li/li14.html
claim: "The c = 1 case of Conjecture 4 places a maximum of the fixed-length composition counts at the floor of the binary logarithm or its successor."
strata_touched:
  - D5/S3/Combinatorics/Partitions/LiCompositionModeRefutation
license: citation-only
triage: anchor
---

# The largest part of a fixed-length composition

## Verified locator

- Jiyou Li, “Asymptotic Estimate for the Multinomial Coefficients,” *Journal of Integer Sequences* **23** (2020), Article 20.1.3, abstract on p. 1, Definition 1 and the composition counts on p. 2, and Conjecture 4 on p. 3. Published online December 28, 2019. [Journal record](https://cs.uwaterloo.ca/journals/JIS/VOL23/Li/li14.html) · [PDF](https://cs.uwaterloo.ca/journals/JIS/VOL23/Li/li14.pdf)
- Jiyou Li, “Asymptotic estimate for the polynomial coefficients,” arXiv:1405.1803v4, December 3, 2014, Conjecture 1.4 on p. 3 and Conjecture 4.1 on p. 7. DOI 10.48550/arXiv.1405.1803 identifies the preprint. [Version 4](https://arxiv.org/abs/1405.1803v4) · [PDF](https://arxiv.org/pdf/1405.1803v4) · [Preprint DOI](https://doi.org/10.48550/arXiv.1405.1803)

## Source statement

Li's a(2n, n, q) counts ordered compositions of 2n into n positive parts with largest part exactly q. Subtracting one from each part identifies the count with the difference of the degree-n coefficients of (1 + x + … + x^(q−1))^n and the polynomial for cap q−1, with zero capped count at cap zero for n > 0. The published abstract uses n > 2. The body of Conjecture 4 says “any n” and gives the c = 1 pair ⌊log₂ n⌋ and ⌊log₂ n⌋ + 1 explicitly. The general-c sentence in the body repeats the successor, while the abstract gives two different indices. Definition 1 uses weak inequalities for unimodality.

## Mathematical scope

At n = 3, largest parts 1 and 2 have counts 0 and 1. Largest part 3 has count 6, refuting the mode-location clause in both printed ranges. The positive counts occur in R. H. Hardin's 2010 OEIS A180281 with the maximum shifted by one. Its first revision credits a formula to Robert Gerbicz. The finite result leaves universal weak unimodality and the earlier preprints' sufficiently-large-n mode claims unresolved. [Data citation and index correspondence](hardin2010a180281.md)
