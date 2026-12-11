---
bibkey: hou2026sumfreedom
authors: Xiang-Dong Hou and Shujun Zhao
year: 2026
title: Further Results on Sum-Freedom of Binary and q-ary Functions
doi: 10.48550/arXiv.2609.31489
url: https://arxiv.org/abs/2609.31489v1
claim: "Version 1, §4.2, printed p. 14 asks for the ranges of the code dimension and minimum weight after Theorem 4.6. Version 2 retains the code definition and omits the question."
strata_touched:
  - D5/S3/Arith/Additive/HouZhaoTernaryPlaneRange
  - D5/S3/Arith/Additive/HouZhaoFirstOrderRange
license: citation-only
triage: anchor
---

## Verified locator

DOI 10.48550/arXiv.2609.31489. The range question appears in §4.2 of v1, printed p. 14, immediately after Theorem 4.6. The later version keeps (4.7) in §4.2, printed p. 13, and Theorem 4.6 on printed p. 14. Remark 4.7 follows the theorem directly in v2. [arXiv v1](https://arxiv.org/abs/2609.31489v1) · [v1, p. 14](https://arxiv.org/pdf/2609.31489v1#page=14) · [v2, pp. 13–14](https://arxiv.org/pdf/2609.31489v2#page=13)

## Source statements

> If the dimension $k$ and the minimum weight $d$ of $C_s(f)$ depend on the sum-free function $f$, what are the ranges for $k$ and $d$?

In (1.1), sum-freedom of order $s$ means that the sum of $f$ on every affine $s$-plane is nonzero. In both versions (4.7) defines $C_s(f)$ as the kernel of the parity-check matrix whose upper block generates $R_q(s(q-1)-1,n)$ and whose lower block has the columns $f(x)$ at each of the $q^n$ points. The proof of Theorem 4.6 gives the lower bounds on dimension and minimum weight for $q>2$ and $1\le s\le n-1$. [v1, §4.2](https://arxiv.org/pdf/2609.31489v1#page=14) · [v2, §4.2](https://arxiv.org/pdf/2609.31489v2#page=13)

## Ternary-plane scope

At $(q,n,s)=(3,2,1)$ the Reed–Muller block is the evaluation span of $1,x,y$. The remaining rows are the two output coordinates of the map. The question in the fixed case concerns all first-order sum-free maps, including those with redundant parity rows. The parameter pair consists of the dimension of this original nine-coordinate kernel and the minimum Hamming weight of a nonzero word in it. The related dimension and minimum-weight dossiers share this source. [Ternary-plane range dossier](../../Problems/hou-zhao-2026-ternary-plane-code-range.md)

## Ternary first-order scope

For $q=3$ and $s=1$, the first-order Reed–Muller block is the evaluation span of the constant and all input coordinates. With the $n$ output-coordinate rows this gives the original parity kernel on $3^n$ positions. For every $n\ge 2$, the attainable minimum weights over all first-order sum-free maps are exactly four and five in the extended naturals. For every natural $n$ and every map, minimum weight at least five forces kernel dimension $3^n-2n-1$ with natural-number subtraction. The threshold includes infinity for the zero code. [Ternary first-order distance-range dossier](../../Problems/hou-zhao-2026-ternary-first-order-distance-range.md)
