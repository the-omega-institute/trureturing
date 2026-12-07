---
bibkey: lin2026takagi
authors: Yu-Chia Lin
year: 2026
title: The Takagi Function and the Maximum Span of Interval Edge-Colorings
doi: 10.48550/arXiv.2612.05310
url: https://arxiv.org/abs/2612.05310v1
claim: "Theorems 1.1 and 1.2 and Lemma 3.6 give the upper bounds of 23 and 31 at orders 15 and 19. Section 11 asks which odd orders attain these bounds."
strata_touched:
  - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential
  - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring
  - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/EventCuts
  - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/WitnessCertificate
  - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Potential15
  - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15
  - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Optimum15
  - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Potential19
  - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Witness19
  - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Optimum19
  - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21
  - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Arithmetic
  - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Witness21
  - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Optimum21
license: citation-only
triage: anchor
---

# Maximum spans of interval edge colorings at orders 15, 19 and 21

Section 1 considers finite simple graphs with at least one edge. An interval
edge coloring uses every color from 1 to its span, gives distinct colors to
edges sharing an endpoint, and has consecutive incident colors at each
nonisolated vertex. The definition includes disconnected graphs and isolates.

Lin writes in §11 on printed page 31.

> Characterizing which odd orders satisfy M(n) = W*(n) (beginning at n = 15),
> and determining the remaining non-divisible cases of Mᵣ(n), are natural
> directions for further work.

In the paper's notation, D(n) = ⌈nT(1/n)⌉ and W*(n) = 2n − 2 − D(n).
Lemma 3.6 gives D(15) = D(19) = 5. Theorem 1.1 therefore gives upper
bounds 23 and 31, and Theorem 1.2 places the maxima in {22, 23} and
{30, 31}. The exact values 15T(1/15) = 62/15 and 19T(1/19) = 2334/511
follow by summing the periodic distance terms in the §1 Takagi series.
The distances repeat with periods 4 and 9, respectively, and each
successive period is weighted by 2⁻⁴ or 2⁻⁹, respectively.

The formal proof adapts the analytic argument of Lemmas 2.1–2.2 and 3.3 and
Theorem 3.4. Entry and exit cuts of a coloring give triangular inequalities
from the capacity of the underlying simple graph. A discrete minimum
principle and the two finite integer comparisons rule out spans 24 and 32.
Initial palette truncation extends both bounds to every larger span. The
92-edge and 152-edge colorings attain the bounds at the two orders, settling
these cases of the odd-order equality question. The coloring carrier admits
span zero for the empty graph. Every positive span requires an edge, so the
maxima agree with the paper's convention.

At order 21, Theorem 1.2 gives the bounds 34 and 35. Lin’s Theorem 11.1 caps the color count in an overlapping window by the minimum of the graph’s maximum degree and the bound from the two cuts. The Lean proof uses the order-only consequence with 20 in place of the maximum degree, which is at most 20 on 21 vertices. That bound and the triangular capacities exclude span 35 through fourteen kernel-checked integer boxes. The general four-clique attachment construction applied to a color-1 edge of the order-19 witness attains 34. Thus the equality question has a negative answer at order 21. [Order-21 question](https://github.com/the-omega-institute/trureturing/issues/41127)

The paper is cited for the mathematical source. The Lean proof and edge
lists are repository-derived under the repository's Apache-2.0 license.
Yu-Chia Lin's companion verifier was used as an external check. Its source
is pinned at commit 7ac6a3908fae8d382faab959af3b61a68897b3da and carries the MIT
license, Copyright (c) 2026 YU-CHIA LIN.

- [Pinned paper, §§1–3 and §11](https://arxiv.org/pdf/2612.05310v1)
- [Order-15 edge data](https://github.com/the-omega-institute/trureturing/issues/40692)
- [Order-19 edge data](https://github.com/the-omega-institute/trureturing/issues/40703)
- [Companion verifier](https://github.com/dreamjade/Interval_Coloring/blob/7ac6a3908fae8d382faab959af3b61a68897b3da/verify.py)
- [Companion MIT license](https://github.com/dreamjade/Interval_Coloring/blob/7ac6a3908fae8d382faab959af3b61a68897b3da/LICENSE)

## Verified locator

- DOI: https://doi.org/10.48550/arXiv.2612.05310
- URL: https://arxiv.org/abs/2612.05310v1
- PDF: https://arxiv.org/pdf/2612.05310v1
- Scope: §1, Theorems 1.1–1.2, Lemmas 2.1–2.2 and 3.3, Theorem 3.4, Lemma 3.6, Theorem 11.1 on printed page 30 and the concluding question in §11 on printed page 31.
