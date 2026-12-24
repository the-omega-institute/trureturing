---
bibkey: carlitzriordan1963centraldifferences
authors: Leonard Carlitz, John Riordan
year: 1963
title: "The Divided Central Differences of Zero"
doi: 10.4153/CJM-1963-010-8
url: https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00029278
claim: "Equation (18) expresses the even divided central difference as an alternating convolution of two Stirling numbers of the second kind."
strata_touched: []
license: citation-only
triage: anchor
---

# Carlitz and Riordan's even central factorial numbers

## Verified locator

[Canadian Journal of Mathematics 15 (1963), pp. 94–100, DOI 10.4153/CJM-1963-010-8](https://doi.org/10.4153/CJM-1963-010-8) · [Published text, equations (9)–(10), p. 95, and equation (18), p. 97](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00029278)

## Mathematical results

Carlitz and Riordan define $K_{a-1,r}$ for $a\ge r\ge1$ by the expansion of $z^{2a}$ in the central factorial basis in equation (9). Equation (10) gives $K_{a-1,r}=\delta^{2r}z^{2a}|_{z=0}/(2r)!$, where $\delta f(z)=f(z+1/2)-f(z-1/2)$. With $A_{j,r}=S(j,r)$, the ordinary generating functions (14) and (15) give their equation (18)

$$
K_{a-1,r}=\sum_{t=r}^{2a-r}(-1)^{r+t}A_{t,r}A_{2a-t,r}.
$$

The paper derives this identity by multiplying generating functions. [Canadian Journal of Mathematics 15 (1963), pp. 94–100](https://doi.org/10.4153/CJM-1963-010-8) · [Published text, equations (9)–(10) and (14)–(18)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00029278)

Applying $\delta^{2r}$ to $e^{xz}$ and evaluating at $z=0$ gives $(2\sinh(x/2))^{2r}$. The coefficient of $x^{2a}/(2a)!$ in $(2\sinh(x/2))^{2r}/(2r)!$ is therefore $K_{a-1,r}$. For partitions into $2r$ odd-sized blocks, Rényi's equation (2.22) gives the exponential generating function $\sinh(x)^{2r}/(2r)!$. Substituting $2x$ into the divided-central-difference series and dividing by $2^{2r}$ gives this odd-block series. At degree $2a=m+2r$, this multiplies the coefficient by $2^m$. For even $m$, set $a=r+m/2$ and $t=r+k$ in (18). The sum becomes $\sum_{k=0}^{m}(-1)^k S(k+r,r)S(m-k+r,r)$, which is the odd-block count divided by $2^m$. [Rényi, §2, pp. 88–89](https://real-j.mtak.hu/499/1/MATFIZ_16.pdf) · [Corollary 4.7, p. 12](https://arxiv.org/pdf/1708.09804v1#page=12) · [Sign-reversing involution](../../Problems/ehrenborg-happ-hedmark-hettle-2017-stirling-sign-involution.md)

For $m=2d$, equation (14) also gives $K_{r+d-1,r}=h_d(1^2,\ldots,r^2)$. Matsumoto and Novak use the notation $T(a,r)$ for $K_{a-1,r}$ and describe a partition model in §4 after equation (4.7). Partition the labels $1,1',\ldots,a,a'$ into $r$ blocks, requiring a block that first meets slot $j$ to contain both $j$ and $j'$. To convert an even-segment restricted-growth word with $r$ records and $2d$ ordinary letters into this model, scan records and adjacent pairs within each segment as successive slots, with $a=r+d$. A record creates a block containing both labels of that slot. An ordinary pair assigns the unprimed and primed labels to its two indicated blocks, in order. Conversely, scan the slots by increasing index. If a block first appears at the current slot, its two labels are together by the defining condition, and the slot gives a record. Otherwise its two labels give an ordinary pair in their unprimed and primed order. Order the created blocks by their first slots. These operations recover the exact word or partition in either direction. [Matsumoto and Novak, International Mathematics Research Notices 2013(2), pp. 362–397](https://doi.org/10.1093/imrn/rnr267) · [Open text, §4](https://arxiv.org/pdf/0905.1992v3) · [Odd-block fiber bijection](../../Problems/ehrenborg-happ-hedmark-hettle-2017-odd-block-fibers.md)
