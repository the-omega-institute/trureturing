---
bibkey: kulanowakowski2024planar
authors: Mateusz Kula and Piotr Nowakowski
year: 2024
title: Achievement Sets of Series in ℝ²
doi: 10.1007/s00025-024-02239-8
url: https://arxiv.org/abs/2312.08155v1
claim: Question 6.1 asks for absolutely convergent coordinate series whose horizontal zero section is not a set of P-sums.
strata_touched:
  - D5/S3/Topology/Measures
license: citation-only
triage: anchor
---

# Planar achievement sections and independent digits

## Verified locator

- Journal article: https://doi.org/10.1007/s00025-024-02239-8
- Fixed arXiv v1: https://arxiv.org/abs/2312.08155v1
- Question 6.1: https://arxiv.org/html/2312.08155v1#S6.Thmtheorem1

Section 1 defines the achievement set of an absolutely convergent series
using every Boolean sequence of selections. For a planar series the same
selection applies to both coordinates. Section 4 defines a set of
$P$-sums by a fixed finite real alphabet $P$ and an absolutely summable
real sequence $(a_n)$ with $|a_n|\geq |a_{n+1}|>0$ at each index.
Every sequence of digits from $P$ is independently allowed.

Question 6.1 asks whether there exist absolutely convergent real series
$\sum_n x_n$ and $\sum_n y_n$ for which the horizontal zero section
$\{z:(z,0)\in E(x,y)\}$ fails to be a set of $P$-sums.
Problem 26 of the achievement-set survey asks whether every vertical
section is a set of $P$-sums. Swapping coordinates sends a horizontal
zero-section counterexample to a vertical zero-section counterexample,
so an affirmative answer to Question 6.1 refutes Problem 26.
[Survey note](../Topology/glabpruswisniowski2025achievement.md) ·
[Problem 26](https://arxiv.org/html/2512.17285v1#Thmproblem26)

The head $(1,-1)$ followed by the pairs
$(2^{-(n+1)},2^{-(n+1)})$ and $(0,2^{-(n+1)})$ for $n\geq0$ gives
horizontal zero section $\{0\}\cup[1,2]$. Swapping the coordinates
gives the same vertical zero section. Its isolated zero and infinite
interval obstruct all finite independent-digit presentations, even
without the coefficient ordering or nonzero-coefficient requirement.
[Formal source](../../D5/S3/Topology/Measures/KulaPlanarSectionRefutation.lean)

The same section follows from the authors' published example in §3,
1(b), with one copy each of $(1,1)$ and $(-1,1)$ prepended to the
unit-square series. Apply $F(u,v)=(v,2u+v)$ using the linear-image
property stated in §3. The line $2u+v=0$ meets the unshifted square
only at the origin. It intersects the square shifted by $(-1,1)$
in the segment $u=-v/2$ for $1\le v\le2$. The two other squares
lie in $2u+v>0$. The first coordinates of the images are exactly
$\{0\}\cup[1,2]$. [§3, Example 1(b)](https://arxiv.org/html/2312.08155v1#S3)

The obstruction uses the one-digit perturbation from Nymann–Sáenz,
Theorem 2.3, p. 308. The argument requires two distinct digits. The
formal proof also handles eventually zero coefficients by showing
that their independent-digit sum set is finite.
[Nymann–Sáenz note](nymannsaenz1997psums.md) ·
[Problem dossier](../../Problems/glab-2025-planar-section-psums.md)
