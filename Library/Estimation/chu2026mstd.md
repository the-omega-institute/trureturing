---
bibkey: chu2026mstd
authors: Hùng Việt Chu
year: 2026
title: "When Undergraduates Become Discoverers: Finite Reduction, MSTD Sets, and Fibonacci Numbers"
doi: 10.48550/arXiv.2612.25432
url: https://arxiv.org/abs/2612.25432v1
claim: Question 3.3 asks whether the asymptotic non-Fibonacci proportion has infimum equal to the lower bound in Theorem 1.4.
strata_touched:
  - D5/S3/Combinatorics/ExtremalDensity/ChuFibonacciMoments
  - D5/S3/Combinatorics/ExtremalDensity/ChuFibonacciSharpness
license: citation-only
triage: anchor
---

## Verified locator

Hùng Việt Chu, *When Undergraduates Become Discoverers: Finite Reduction, MSTD Sets, and Fibonacci Numbers*, arXiv:2612.25432v1, 15 December 2026. [Version record](https://arxiv.org/abs/2612.25432v1) · [PDF](https://arxiv.org/pdf/2612.25432v1)

The source spans used are the definitions and Example 1.1 (pp. 2–3), the lower-bound derivation and Question 3.3 (pp. 22–23), and Appendix B’s proofs of estimates (3.1) and (3.2) (pp. 31–35). [Preprint DOI](https://doi.org/10.48550/arXiv.2612.25432)

## Source definitions and question

The Fibonacci set is $F=\{0,1,2,3,5,8,\ldots\}$. An MSTD set is a finite subset $A$ of $\mathbb Z$ with $|A+A|>|A-A|$. Example 1.1 uses $\{0,2,3,4,7,11,12,14\}$ with 26 sums and 25 differences. [Definitions and example, pp. 2–3](https://arxiv.org/pdf/2612.25432v1#page=2)

Question 3.3 defines $\beta(F)$ as the infimum of $\liminf_n |A_n\setminus F|/|A_n|$ over sequences of MSTD sets with $|A_n|\to\infty$. Its sharpness clause asks “Is $\beta(F)=1-\alpha_0$?” Theorem 1.4 uses the root $\alpha_0\in(0,1)$ of $\alpha_0^2(2-\alpha_0)=1/2$. [Root, p. 22](https://arxiv.org/pdf/2612.25432v1#page=22) · [Question, p. 23](https://arxiv.org/pdf/2612.25432v1#page=23)

Appendix B bounds the singleton total and the ordered intersection total for $T_x=(x-B)\setminus(B-B)$, where $B=A\cap(F\setminus\{0\})$ and $x\in A\setminus B$. The Lean proof derives explicit constants and uses the pair-reversal identity to apply second-order inclusion–exclusion to unordered pairs. [Appendix B, pp. 31–35](https://arxiv.org/pdf/2612.25432v1#page=31)
