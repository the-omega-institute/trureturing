---
bibkey: liutangzhang2026squareenergy
authors: Yinchen Liu, Quanyu Tang and Shengtong Zhang
year: 2026
title: The positive and negative square-energy conjecture
doi: 10.48550/arXiv.2607.18031
url: https://arxiv.org/abs/2607.18031v1
claim: "Theorem 1.2 establishes min(s⁺,s⁻) ≥ N−1 for every connected graph."
strata_touched:
  - D5/S3/Combinatorics/SpectralGraph/CazenaveRandicLogBound
license: citation-only
triage: anchor
---

# The positive and negative square-energy conjecture

## Verified locator

- DOI: [10.48550/arXiv.2607.18031](https://doi.org/10.48550/arXiv.2607.18031).
- Version: https://arxiv.org/abs/2607.18031v1.
- [Theorem 1.2, p. 2](https://arxiv.org/pdf/2607.18031v1#page=2), for the two square energies of a connected graph.

Theorem 1.2, p. 2, establishes the lower bound on both square energies of a connected graph. The negative energy sums λ² over the strictly negative ordinary adjacency eigenvalue occurrences with multiplicity. The canonical graph proof derives this negative component through the existing supported DNN inequality for the nonedge fold of the positive spectral part.

The authors' Lean code states `SquareEnergy.card_sub_one_le_negativeSquareEnergy` and `card_sub_one_le_min_squareEnergy` at the pinned commit. The repository proof uses its own existing DNN machinery.

[Theorem 1.2](https://arxiv.org/pdf/2607.18031v1#page=2) · [Author code](https://github.com/ShengtongZhang-alt/Sq/blob/df80e517f78202298f02f2637a39ff4ad3f6b4c5/Sq/Main.lean) · [Nullius adaptation](https://nulliuslabs.com/results/randic-lambda2-plus-one/)
