---
bibkey: lin2026takagi
authors: Yu-Chia Lin
year: 2026
title: The Takagi Function and the Maximum Span of Interval Edge-Colorings
doi: 10.48550/arXiv.2612.05310
url: https://arxiv.org/abs/2612.05310v1
claim: "Section 11 explicitly names order 15 as the first order in the remaining odd-order equality question. Theorem 1.1 and Lemma 3.6 give the upper bound of 23 at that order."
strata_touched:
  - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Potential15
  - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Coloring15
  - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Events15
  - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15
  - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Optimum15
license: citation-only
triage: anchor
---

# Maximum span of interval edge-colorings at order 15

Section 1 considers finite simple graphs with at least one edge. An interval
edge coloring uses every color from 1 to its span, assigns distinct colors to
edges sharing an endpoint, and has consecutive incident colors at each
nonisolated vertex. The definition includes disconnected graphs and isolates.

Section 11, printed page 31, states:

> Characterizing which odd orders satisfy M(n) = W*(n) (beginning at n = 15),
> and determining the remaining non-divisible cases of Mᵣ(n), are natural
> directions for further work.

Theorems 1.1 and 1.2 and Lemma 3.6 give the two possible values 22 and 23 at
order 15. In the paper's notation the upper bound is
W*(15) = 2·15 − 2 − ⌈15 T(1/15)⌉ = 23. Indeed the distances in the Takagi
series repeat after four doublings, giving 15 T(1/15) = 62/15.

The formal upper bound uses the order-15 comparison in Lemmas 2.1–2.2,
Theorem 3.4 and Lemma 3.6. It constructs the events, derives the triangular
inequalities from the matching capacity of the actual edge set, and checks
the finite comparison inequalities. The 92-edge attaining coloring settles
the indicated case n = 15. The classification of other odd orders and the
clique-restricted question are separate. The formal proof uses Mathlib and
Lean's kernel to establish the bound.

- [Pinned paper, §§1–3 and §11](https://arxiv.org/pdf/2612.05310v1)
- [Order-15 preregistration and witness digest](https://github.com/the-omega-institute/trureturing/issues/40692)

## Verified locator

- DOI: https://doi.org/10.48550/arXiv.2612.05310
- URL: https://arxiv.org/abs/2612.05310v1
- PDF: https://arxiv.org/pdf/2612.05310v1
- Scope: Definition in §1, Theorems 1.1–1.2, Lemmas 2.1–2.2, Theorem 3.4, Lemma 3.6, and the concluding question in §11 on printed page 31.
