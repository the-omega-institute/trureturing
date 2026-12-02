---
bibkey: gawronulas2024compositions
authors: Filip Gawron and Maciej Ulas
year: 2024
title: Signs behaviour of sums of weighted numbers of compositions
doi: 10.1007/s11139-024-01006-1
url: https://arxiv.org/abs/2401.17386v1
claim: "The preceding remarks predict eventual sign periodicity for weighted ordered compositions with parts 1 through even m. The printed conjectures state periodicity of the integer values and give a two-block sign word for k at least 2(m+1)."
strata_touched:
  - D5/S1/Recurrence/Partitions/GawronUlasFactorialSignConjecture
license: citation-only
triage: anchor
---

# Gawron–Ulas weighted composition signs

## Verified locators

The 2024 preprint is arXiv:2401.17386v1. Its introduction defines the count and weight on p. 2. Proposition 3.3(2) on p. 7 gives the even-$m$ result for $k=0$. Remark 3.4 and Conjecture 3.5 are on p. 8. [Preprint record](https://arxiv.org/abs/2401.17386v1) · [Definition](https://arxiv.org/pdf/2401.17386v1#page=2) · [Proposition 3.3(2)](https://arxiv.org/pdf/2401.17386v1#page=7) · [Remark 3.4 and Conjecture 3.5](https://arxiv.org/pdf/2401.17386v1#page=8)

The journal version is *The Ramanujan Journal* **66** (2025), article 32, DOI 10.1007/s11139-024-01006-1. Its introduction defines the count and weight on p. 3. Proposition 3.4(2) on p. 9 gives the even-$m$ result at $k=0$. Remark 3.6 and Conjecture 3.7 are on p. 10. [Journal article](https://doi.org/10.1007/s11139-024-01006-1) · [Definition](https://link.springer.com/content/pdf/10.1007/s11139-024-01006-1.pdf#page=3) · [Proposition 3.4(2)](https://link.springer.com/content/pdf/10.1007/s11139-024-01006-1.pdf#page=9) · [Remark 3.6 and Conjecture 3.7](https://link.springer.com/content/pdf/10.1007/s11139-024-01006-1.pdf#page=10)

## Source formulations

For $A=\{1,\ldots,m\}$, $c_A(i,n)$ counts ordered compositions of $n$ with exactly $i$ parts in $A$. The introductions define $S_{A,k}(n)=\sum_{i=0}^{n}(-1)^i i^k c_A(i,n)$. Both abstracts display $(-1)^k$ in that sum. The conjecture uses the variable defined in the body. [Preprint](https://arxiv.org/pdf/2401.17386v1#page=2) · [Journal](https://link.springer.com/content/pdf/10.1007/s11139-024-01006-1.pdf#page=3)

Both conjectures print $((-1)^n S_{A,k}(n))_{n\in\mathbb N}$ with no outer sign operator. For even $m$, they assert eventual period length $2(m+1)$ and specify the period word $(1_{m+1},(-1)_{m+1})$ for $k\ge 2(m+1)$. The preceding remarks state periodicity for $\operatorname{sgn}((-1)^n S_{A,0}(n))$ and predict its persistence for $k>0$. The dossier uses this context to read the block word up to cyclic shift, and proves its phase explicitly. The $k=0$ word already appears in the source propositions. An author-issued correction remains unverified. [Preprint, p. 8](https://arxiv.org/pdf/2401.17386v1#page=8) · [Journal, p. 10](https://link.springer.com/content/pdf/10.1007/s11139-024-01006-1.pdf#page=10) · [Proof and scope](../../Problems/gawron-ulas-2024-composition-sign-conjecture-3-5.md)

## Related literature and priority

The frozen motivation concerns the authors' earlier, unordered factorial-partition conjecture. Its counterexample uses $\{1,2,6\}$ and weight $k=2$. Cinna Davis's result addresses the separate conjecture about unordered partitions with parts congruent to $1$ modulo $3$. [Factorial-partition dossier](../../Problems/gawron-ulas-2022-factorial-sign-conjecture-4-4.md) · [Davis's scope audit](https://itsdavis.com/solved-conjectures/results/gawron-ulas-partition-signs/audit/)

MathDB entry 370197 associates the composition preprint with a displayed conjecture about eventual four-periodicity of projective resolutions of $C_p$-Mackey functors. Entry 353583 concerns the factorial-partition problem. The bounded review of repository records, MathDB, Crossref and OpenAlex found no earlier resolution of the same composition conjecture. Publication priority and completeness of that search remain unverified. [MathDB 370197](https://mathdb.com/p/370197/eventual-4-periodicity-conjecture-for-c-p-mackey-functors) · [MathDB 353583](https://mathdb.com/p/353583/factorial-set-sign-conjecture-for-weighted-partition-sums) · [Crossref](https://api.crossref.org/works/10.1007/s11139-024-01006-1) · [OpenAlex](https://openalex.org/W4406887871)
