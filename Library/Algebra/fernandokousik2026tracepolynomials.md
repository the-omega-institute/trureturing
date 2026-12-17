---
bibkey: fernandokousik2026tracepolynomials
authors: Neranga Fernando; Bhitali Kousik
year: 2026
title: "A further study of polynomial $g_{n,q}$ over finite fields"
doi: 10.48550/arXiv.2606.01037
url: https://arxiv.org/abs/2606.01037v1
claim: "Question 6.2 fixes q = 4 and e > 2 and asks when the displayed g_{n,4} permutes the field of order 4^e. Table 1 records (n,e;q) = (149,3;4) as desirable."
strata_touched:
  - D5/S3/Arith/FiniteFields/QuarticTraceDegreeThree
license: citation-only
triage: anchor
---

# A further study of polynomial $g_{n,q}$ over finite fields

## Verified locator

Neranga Fernando and Bhitali Kousik, arXiv:2606.01037v1, 31 May
2026. Equation (1.1) on printed page 1 defines $g_{n,q}$ by the
coset-sum identity. Section 2 defines the partial trace polynomials
$S_j$ on page 3. The printed locators are Question 6.2 (p. 17) and
Appendix Table 1 (pp. 19–21), with the corresponding entry on p. 20.
[arXiv v1](https://arxiv.org/abs/2606.01037v1)
[DOI](https://doi.org/10.48550/arXiv.2606.01037)
[Equation (1.1)](https://arxiv.org/pdf/2606.01037v1#page=1)
[Trace notation](https://arxiv.org/pdf/2606.01037v1#page=3)
[Question 6.2](https://arxiv.org/pdf/2606.01037v1#page=17)
[Table 1](https://arxiv.org/pdf/2606.01037v1#page=20)

## Question 6.2

For $q=4$ and $e>2$, Question 6.2 sets
$n=1+4^{e-2}+4^{e-1}+2\cdot4^e$ and displays
$$
g_{n,4}=S_{e-1}S_e+S_2^{4^{e-2}}S_{e-1}+S_e^2,\qquad
S_j(X)=\sum_{i=0}^{j-1}X^{4^i}.
$$
It asks when this polynomial permutes $\mathbb F_{4^e}$.
Table 1 records $(149,3;4)$, the member of this family at $e=3$.
The exact criterion is bijective evaluation if and only if $e=3$
for every $e>2$ and every field of order $4^e$.
[Question 6.2](https://arxiv.org/pdf/2606.01037v1#page=17)
[Table 1](https://arxiv.org/pdf/2606.01037v1#page=20)

## Related literature

Fernando–Hou already recorded the positive case $(149,3;4)$ in
Table 1 of their 2015 preprint. DeepMind's Lean formalization verifies
the trace reduction and expresses the $n=149$ specialization as an
equivalence to a polynomial permutation test.
[Fernando–Hou, Table 1](https://arxiv.org/pdf/1503.03162)
[DeepMind Lean source](https://github.com/google-deepmind/formal-papers-2026/blob/main/arxiv/2606.01037/Papers/arxiv_2606_01037/OpenQuestions.lean#L975)

He’s *Trace fibers and exact permutation criteria for exponent
families* treats Questions 6.1, 6.3, 6.4 and 3.7.
[He preprint](https://doi.org/10.5281/zenodo.24669699)
[Indexed abstract](https://openalex.org/W7241615987)

A bounded search of arXiv, OpenAlex, and Zenodo as of 15 December 2026
found no public proof of the full equivalence. Publication priority for
the uniform exclusion of odd $e\ge7$ remains unverified beyond that search.
