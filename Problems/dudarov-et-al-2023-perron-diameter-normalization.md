---
slug: dudarov-et-al-2023-perron-diameter-normalization
bibkey: dudarov2023image
doi: 10.48550/arXiv.2307.04740
url: https://arxiv.org/html/2307.04740v1#S2.Ex10
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/SpectralGraph/PerronDiameter/PrintedNormalization.result
---

# Diameter bounds for graph distance Perron vectors

In §2.3 of *On the image of graph distance matrices*, Dudarov et al. ask for
one function $f$ with $f(d)\to0$ as $d\to\infty$ such that
$$\frac{\langle v,\mathbf 1\rangle}{n}\ge\frac{1+f(d)}{\sqrt 2}$$
for graphs of order $n$ and diameter $d$, where $v$ is the nonnegative unit
Perron eigenvector of the distance matrix. Theorem 10 and Theorem 11 on p. 5
both divide by $\sqrt n$. The unnumbered problem on p. 6 divides by $n$.
[Library note](../Library/LinearAlgebra/dudarov2023image.md) · [Pinned display](https://arxiv.org/html/2307.04740v1#S2.Ex10) · [Issue #36585](https://github.com/the-omega-institute/trureturing/issues/36585)

## Printed denominator

Let $f\colon\mathbb N\to\mathbb R$ tend to zero. For each $d\ge1$, the path
on $n=d+1$ vertices has diameter $d$. Its distance matrix $D$ is symmetric,
nonnegative and irreducible because every off-diagonal distance is positive.
Perron–Frobenius provides a positive eigenvector at the spectral radius,
which can be scaled to satisfy $\sum_i v_i^2=1$. With $S=\sum_i v_i$,
Cauchy–Schwarz gives
$$0\le \frac{S}{n}\le\frac{1}{\sqrt n}=\frac{1}{\sqrt{d+1}}\longrightarrow 0.$$
The proposed right-hand side tends to $1/\sqrt 2$. For a direct
contradiction choose the path so that $f(d)>-1/2$ and $n\ge16$. Then
$S/n\le 1/4 < (1+f(d))/\sqrt 2$. The argument allows either sign for $f$.
The Lean proof uses the lower bound $m+1\le\operatorname{diam}(P_{m+2})$
from the walk between the first and last vertices, which suffices to take the
diameter beyond the convergence threshold.

The sole resolution edge is `PrintedNormalization.result` for
`PrintedNormalization.claim`. The claim quantifies first over one $f$ and its
limit, then over every finite connected simple graph of positive diameter and
every nonnegative unit distance eigenvector at the spectral radius.
`PrintedNormalization.distanceMatrix` casts native shortest-path edge counts
to real entries. `PrintedNormalization.IsUnitPerron` requires a nonnegative
real eigenvalue, coordinate nonnegativity, unit squared norm, the matrix
eigenvector equation and equality of the eigenvalue with the spectral radius
of the complexified matrix. The result has type `¬ claim`.

## Square-root denominator

Let $G$ be a finite connected simple graph with $n\ge2$ and diameter $d\ge1$.
Its real distance matrix $D$ has zero diagonal, is symmetric, satisfies
the triangle inequality, and has off-diagonal entries in $[1,d]$. Let
$v\ge0$, $\sum_i v_i^2=1$, and $Dv=\lambda v$. Since $S=\sum_i v_i>0$,
summing the eigenvector equations by columns gives
$\lambda S\ge(n-1)S$ and hence $\lambda\ge n-1>0$.

For any fixed vertex $i$, multiply $D_{jk}\le D_{ji}+D_{ik}$ by $v_jv_k$
and sum over $j,k$. Symmetry and the eigenvector equation yield
$$\lambda=v^{\mathsf T}Dv\le2S(Dv)_i=2S\lambda v_i.$$
The diagonal zero and the diameter bound likewise give
$\lambda v_i\le d(S-v_i)$. Set $B=n-1+d$. These inequalities give
$2Sv_i\ge1$ and $Bv_i\le dS$. Each product
$(2Sv_i-1)(dS-Bv_i)$ is nonnegative. Summing and using both
$\sum_i v_i=S$ and $\sum_i v_i^2=1$ gives
$$0\le \sum_i(2Sv_i-1)(dS-Bv_i)
  = S\bigl(2dS^2-((d+1)n+d-1)\bigr).$$
Cancel $S>0$ to obtain $2dS^2\ge(d+1)n+d-1$. Dropping the nonnegative
term $d-1$ and taking square roots gives
$$\frac{S}{\sqrt n}\ge\frac{\sqrt{1+1/d}}{\sqrt 2}
  =\frac{1+f(d)}{\sqrt2},\qquad f(d)=\sqrt{1+1/d}-1>0.$$
The limit $1/d\to0$ and continuity of the square root give $f(d)\to0$.
For a connected graph of diameter zero, $n=1$ and the nonnegative unit vector
has $S=1$. The same normalized bound is an equality with
$f(0)=\sqrt2-1$. The paper's Theorem 11 gives the stronger bound at $d=2$.
[Proof in #36585](https://github.com/the-omega-institute/trureturing/issues/36585#issuecomment-7288272931) · [Theorem 11](https://arxiv.org/html/2307.04740v1#Thmtheorem11)

| Lean declaration | Statement it supplies |
| --- | --- |
| `CoordinateBounds.sq_sum_lower_bound` | Squared estimate on a finite index type of cardinality at least two for a symmetric real kernel with zero diagonal, triangle inequality and off-diagonal entries in $[1,d]$, where $d\ge1$. |
| `GraphEstimate.distance_eigenvector_sq_sum_lower_bound` | Squared estimate for `SimpleGraph.dist` on a finite connected graph of positive diameter. |
| `GraphEstimate.diameterImprovement`, `GraphEstimate.diameterImprovement_pos`, `GraphEstimate.tendsto_diameterImprovement` | The correction on natural diameters, strict positivity including zero, and its limit at infinity. |
| `GraphEstimate.distance_eigenvector_normalized_lower_bound` | Square-root-normalized estimate on every finite connected graph, including the singleton. |

The positive theorems assume a nonnegative unit vector and the pointwise
distance eigenvector equation. Every unit Perron vector with the sign fixed
in §2.3 satisfies those hypotheses. The two normalizations concern one source
problem. [PR #36610](https://github.com/the-omega-institute/trureturing/pull/36610)
