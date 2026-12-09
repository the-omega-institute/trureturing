---
bibkey: thawinrak2026preorderfilter
authors: Warut Thawinrak
year: 2026
title: "Preorder-Filter Polytopes: Lattice-Point Enumeration, Magic Positivity, and Beyond"
doi: 10.48550/arXiv.2612.13314
url: https://arxiv.org/abs/2612.13314v1
claim: Conjecture 6.1 asserts magic positivity for every positive integral weighting of a bipartite graph whose unit-weight polytope contains the all-ones vector.
strata_touched:
  - D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity
  - D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Problem64
license: citation-only
triage: anchor
---

# Magic positivity of trimmed coordinate-simplex sums

For a finite bipartite graph with left neighborhoods $I_i$ in the right
coordinate set, the paper takes $\Delta^0_{I_i}$ to be the convex hull of zero
and the coordinate unit vectors indexed by $I_i$. Equation (10) takes the
Minkowski sum of their dilates by the weights $y_i$. Conjecture 6.1 assumes
that the unit-weight sum contains the all-ones vector and asserts magic
positivity for every choice of integer weights $y_i\geq 1$. Magic positivity
means nonnegativity of every coefficient in the basis $t^i(1+t)^{d-i}$ of
the Ehrhart polynomial, where $d$ is the dimension. The paper draws
real-rootedness of the Ehrhart numerator as a consequence of magic positivity
in Lemma 2.1. [Conjecture 6.1](https://arxiv.org/html/2612.13314v1#S6.Thmlemma1)

Definition 2.3 calls a nonnegative left demand vector $a$ draconian when
$\sum_{i\in A}a_i\leq |\bigcup_{i\in A}I_i|$ for every nonempty left
subset $A$. Lemma 2.5, citing Postnikov's Theorem 11.3, counts the lattice
points of $P_G(y)$ as the sum over these vectors of
$\prod_i\binom{y_i+a_i-1}{a_i}$. Each factor is a rising binomial, with
value one at $a_i=0$, including at $y_i=0$. The identity applies to
nonnegative integral weights. [Lemma 2.5](https://arxiv.org/html/2612.13314v1#S2.Thmlemma5)

Conjecture 6.3 independently asserts real-rootedness for every integral
polymatroid. [Conjecture 6.3](https://arxiv.org/html/2612.13314v1#S6.Thmlemma3)

Problem 6.4 asks for a direct combinatorial interpretation of the factorial-scaled
magic coefficients of preorder polytopes and extends the request to preorder-filter
and cube-augmented polytopes. [Problem 6.4](https://arxiv.org/html/2612.13314v1#S6.Thmlemma4)

## Verified locator

<https://doi.org/10.48550/arXiv.2612.13314> · <https://arxiv.org/abs/2612.13314v1>

[§2.1, Lemma 2.1](https://arxiv.org/html/2612.13314v1#S2.Thmlemma1),
[§2.2, Equation (10), Definition 2.3, and Lemma 2.5](https://arxiv.org/html/2612.13314v1#S2.SS2),
and [§6, Conjectures 6.1 and 6.3](https://arxiv.org/html/2612.13314v1#S6).
