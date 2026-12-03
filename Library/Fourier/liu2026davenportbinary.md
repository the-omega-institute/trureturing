---
bibkey: liu2026davenportbinary
authors: Chao Liu
year: 2026
title: Davenport constants with growing binary rank
doi: 10.48550/arXiv.2610.38447
url: https://arxiv.org/abs/2610.38447v1
claim: "After equation (29), the extremal full Fourier support parameter is posed for every dimension. The dimension-seven value settled here is 20, including frequency zero."
strata_touched:
  - D5/S3/Fourier/LiuDimensionSeven
license: citation-only
triage: anchor
---

# Dimension-seven full Fourier support

## Verified locator

DOI: 10.48550/arXiv.2610.38447

Source: https://arxiv.org/abs/2610.38447v1

Liu poses the extremal support problem after equation (29) in §4, p. 11. Lemma 5.1 and §5.3 give the signed-pair lower bound.

## Dimension seven

The explicit dimension-seven witness is the graph of multiplication in the four-element field with coefficients -1, together with a four-point opposite-sign coset.

The exact result is

$$
\nu_7 = \min\{ |\operatorname{supp}(\widehat f)| : f : (\mathbb F_2)^7 \to \mathbb F_3,\ f^{-1}(0)=\{0\}\}=20.
$$

The support counts the zero frequency. The formal source defines the transform and witness directly over `Fin 7 → ZMod 2` and `ZMod 3`.

The cited source remains the owner of the all-dimensions problem and its Davenport transfer. This note records the dimension-seven settlement and does not assert a result for other dimensions.
