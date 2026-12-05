---
bibkey: desalvo2026negativestein
authors: Stephen DeSalvo
year: 2026
title: "Stein's method for negative binomial and hyper-negative-binomial laws, with applications"
doi: 10.48550/arXiv.2611.00275
url: https://arxiv.org/abs/2611.00275v1
claim: "Section 6 Open Problem 2 asks for an explicit quadratic-spread total-variation bound with a signed correction at the arithmetic continuation parameter."
strata_touched:
  - D5/S3/Analytic/PowerSeries/GeometricSum/Correction
license: citation-only
triage: anchor
---

# Signed correction for a sum of geometric counts

## Verified locator

- DOI: 10.48550/arXiv.2611.00275
- URL: https://arxiv.org/abs/2611.00275v1

Open Problem 2 in §6, p. 34, specifies $W=\sum_j X_j$, $X_j\sim\mathrm{Geom}(1-y_j)$ and $w=\bar y$. It asks to prove $d_{\rm TV}(W,\mathrm{NB}(c,w)+\text{signed correction})\le C\sum_j(y_j-w)^2$ with $C$ explicit. Section 2 gives the arithmetic convention and the geometric law starts at count zero. [Versioned statement](https://arxiv.org/html/2611.00275v1#Thmopenproblem2)

The target and shifted target have shape $c$ and $c+2$ respectively and the same continuation probability $w$. The correction has coefficients $S_2(T_n-P_n)/(2(1-w)^2)$, where $P=\mathrm{NB}(c,w)$ and $T$ is shifted by two counts. Signed total variation uses one half of the sum of absolute coefficient differences. [Registered statement](https://github.com/the-omega-institute/trureturing/issues/40414)

The ordinary bound at this parameter is due to Vellaisamy and Upadhye. Their Theorem 2.2 permits all shapes to be one and gives $p=1-w$. Equations (2.9)–(2.10) supply the exponent difference and the proof uses Jensen nonnegativity. [Prior ordinary bound](https://www.math.uni.wroc.pl/~pms/files/29.2/Article/29.2.2.pdf#page=5)
