---
bibkey: guolizhangzhu2026packing
authors: Liang Guo, Kang Li, Jiawen Zhang, Jingming Zhu
year: 2026
title: "Nuclear dimension of uniform Roe algebras, arXiv:2611.18311v1"
doi: null
url: https://arxiv.org/html/2611.18311v1
claim: "Lemma 2.4: uniform finite metric sparsification gives neighborhood expansion for uncovered subsets of a packing maximizing covered cardinality."
strata_touched:
  - D5/S3/Geometry/MetricSparsification/PackingExpansion
license: "arXiv non-exclusive distribution license"
triage: anchor
---

# Finite metric packing replacement

## Verified locator

- Exact URL: https://arxiv.org/html/2611.18311v1
- Lemma 2.4 and proof: https://arxiv.org/html/2611.18311v1#S2.ThmDef4
- Uniform metric sparsification: Definition 2.3, https://arxiv.org/html/2611.18311v1#S2.ThmDef3
- Finite matching consumer: Lemma 2.5, https://arxiv.org/html/2611.18311v1#S2.ThmDef5
- Version and authors: arXiv:2611.18311v1, Liang Guo, Kang Li, Jiawen Zhang and Jingming Zhu.

The primary HTML states the arXiv perpetual non-exclusive license. This note
and the formalization paraphrase the mathematical argument; no full source
text or third-party figure is reproduced.

The paper works with countable discrete metric spaces of bounded geometry
and Property A. Its Lemma 2.4 chooses a common diameter bound using metric
sparsification, then proves the finite counting implication. The formal
atomic result supplies that uniform finite counting hypothesis directly.
It keeps the actual metric space and finite bounded-diameter blocks and
proves expansion for every maximum of covered cardinality. The radius is
exactly $D=4k(R+S)$. For positive $k$, the integer hypothesis
$4k|Z|\leq4k|\operatorname{cov}(V)|+|Z|$ is the source's coverage
fraction $1-1/(4k)$.

The finite conditional theorem allows $R,S\geq0$ and $k=0$. At $k=0$ its
radius is zero and its cardinal conclusion is trivial; it makes no positive
radius assertion in that case. A common $S$ must be fixed before quantifying
over all finite $Z$. The source's Property A/MSP bridge, infinite diagonal
argument, colored matching and nuclear-dimension conclusion are not proved
by this finite theorem. No originality or exhaustive absence claim is made.
