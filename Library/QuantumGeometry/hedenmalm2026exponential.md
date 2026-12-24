---
bibkey: hedenmalm2026exponential
authors: Haakan Hedenmalm and Song-Yan Xie
year: 2026
title: Exponential Green energies, quantization, and minimizers on compact Riemann surfaces
doi: 10.48550/arXiv.2610.15004
url: https://arxiv.org/abs/2610.15004v2
claim: The squared Bombieri-Weyl norm of a product of three unit linear forms on C^2 is at least 1/4, with equality exactly at equilateral great-circle triangles; for four forms the value 1/9 of the regular tetrahedron is listed as a candidate and its global minimality is posed as a question.
strata_touched:
  - D5/S3/Quantum/PureState/RankTwoGramPermanentFour
license: citation-only
triage: anchor
---

# Exponential Green energies, quantization, and minimizers on compact Riemann surfaces

## Locator

- arXiv DOI: `10.48550/arXiv.2610.15004`
- Version used: <https://arxiv.org/abs/2610.15004v2>
- Statements used: Theorem 6.3.2, Problem 6.3.6, Theorem 6.4.1 and Remark 6.4.3.

## The quantity

For unit vectors $\zeta_1,\dots,\zeta_N\in\mathbb C^2$ with Gram matrix $G$, the squared
Bombieri--Weyl norm of the product of the associated unit linear forms is
$\operatorname{per}G/N!$. Theorem 6.4.1 identifies the exponential Green energy at exponent two
with a multiple of this norm. The same ratio is the probability of projecting the product state
$\zeta_1\otimes\cdots\otimes\zeta_N$ onto the symmetric subspace (Chefles, Andersson and Jex,
J. Phys. A 37 (2004), arXiv:quant-ph/0402125).

## Three and four points

Theorem 6.3.2 expresses the three-point energy through the sum of the squared overlaps and finds
its minimisers, the equilateral triangles inscribed in a great circle. In the present notation
the minimum of $\operatorname{per}G/3!$ is $1/4$.

Remark 6.4.3 lists candidate configurations for $4\le N\le7$; for $N=4$ the squared norm is
$1/9$. Problem 6.3.6 asks to determine whether the candidate configurations are globally minimising
for $4\le N\le8$. The Lean module proves the case $N=4$, with the regular tetrahedra of Bloch
vectors as the only minimisers. The cases $5\le N\le8$ are outside its scope.

## Neighbouring results

U. Etayo, arXiv:1912.05521, Section 5, states the tetrahedral value for four points without proof.
For real correlation matrices of rank at most two, T. H. Pate (Linear Multilinear Algebra 51 (2003),
263--278), as quoted in I. M. Wanless's survey arXiv:2202.01867, gives
$\operatorname{per}A\ge n!/2^{n-1}$, which is $3$ for $n=4$. That bound does not extend to complex
matrices: the complex minimum is $8/3$. For $n=3$ the lower bound $3/2$ on the permanent also
follows from the Grone--Pierce bound for singular correlation matrices quoted in the same survey.
