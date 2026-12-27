---
bibkey: villaretal2021scalars
authors: Soledad Villar, David W. Hogg, Kate Storey-Fisher, Weichi Yao, and Ben Blum-Smith
year: 2021
title: "Scalars are universal: Equivariant machine learning, structured like classical physics"
doi: 10.48550/arXiv.2106.06610
url: https://arxiv.org/abs/2106.06610
claim: "A vector function of several vectors that commutes with all orthogonal maps is a combination of its arguments with invariant coefficients; for rotations a term with generalized cross products has to be added."
strata_touched:
  - D5/S3/Geometry/Orthogonality/EquivariantTuples
license: citation-only
triage: anchor
---

# Equivariant vector functions and the generalized cross product

Soledad Villar, David W. Hogg, Kate Storey-Fisher, Weichi Yao and Ben Blum-Smith, *Scalars are universal: Equivariant
machine learning, structured like classical physics*, Advances in Neural Information Processing Systems 34 (2021),
28848–28863. The numbering below is that of the arXiv version.

- Lemma 1: an $O(d)$-invariant scalar function of vectors is a function of their inner products. Lemma 2: an
  $SO(d)$-invariant scalar function is a function of the inner products and of the $d\times d$ minors of the matrix
  formed by the vectors.
- Lemma 3 and the remark after it: an $O(d)$-equivariant function takes values in the span of its arguments. The same
  argument works for $SO(d)$ unless the span has dimension $d-1$.
- Proposition 4: a vector function of $n$ vectors in $\mathbb R^d$ that is equivariant under $O(d)$ is
  $\sum_t f_t(v_1,\dots,v_n)\,v_t$ with $O(d)$-invariant scalar functions $f_t$.
- Proposition 5: for equivariance under $SO(d)$ the same holds with $SO(d)$-invariant coefficients, except when the
  arguments span a space of dimension $d-1$. In that case generalized cross products of $d-1$ of the arguments have to
  be included.
- Appendix B, equation (23), defines the generalized cross product by
  $\langle v_1\times\dots\times v_{d-1},y\rangle=\det(v_1,\dots,v_{d-1},y)$ for all $y$.

For $d-1$ arguments there are no $d\times d$ minors. Lemma 2 and Proposition 5 together therefore give coefficients
that are functions of the Gram matrix of the arguments.

The results are elementary consequences of the classical invariant theory of the orthogonal group. The uniqueness of
the coefficients of an independent tuple, the length formula and the criterion that a single reflection already
decides are not stated there.

## Verified locator

- DOI: https://doi.org/10.48550/arXiv.2106.06610
- URL: https://arxiv.org/abs/2106.06610
- Lemmas 1, 2 and 3, Propositions 4 and 5, Section 3; Appendix B, equation (23).
