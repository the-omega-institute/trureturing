---
slug: dudarov-et-al-2023-perron-diameter-normalization
bibkey: dudarov2023image
doi: 10.48550/arXiv.2307.04740
url: https://arxiv.org/abs/2307.04740v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/SpectralGraph/PerronDiameter/PrintedNormalization.result
---

# Diameter bounds for graph distance Perron vectors

## Problem

In §2.3 of *On the image of graph distance matrices*, Dudarov et al. ask for
one function $f$ with $f(d)\to0$ as $d\to\infty$ such that
$$\frac{\langle v,\mathbf 1\rangle}{n}\ge\frac{1+f(d)}{\sqrt 2}$$
for graphs of order $n$ and diameter $d$, where $v$ is the nonnegative unit
Perron eigenvector of the distance matrix. Theorem 10 and Theorem 11 on p. 5
both divide by $\sqrt n$. The unnumbered problem on p. 6 divides by $n$.
[Library note](../Library/LinearAlgebra/dudarov2023image.md) · [Pinned display](https://arxiv.org/html/2307.04740v1#S2.Ex10) · [Issue #36585](https://github.com/the-omega-institute/trureturing/issues/36585)

## Motivation

Theorems 10 and 11 use $S/\sqrt n$, where $S=\langle v,\mathbf 1\rangle$.
Theorem 10 gives the limiting value $1/\sqrt2$ on a family of comet graphs,
and Theorem 11 improves that value at diameter two.

## Gap

The problem's use of $S/n$ changes the scale of the bound. The two
denominators lead to separate questions about a correction that vanishes
as the diameter grows.

## Route

A family of paths tests the printed bound. The triangle inequality and
the diameter bound on matrix entries give the square-root estimate.

### Printed denominator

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
If $N$ is the convergence threshold for $f(d)>-1/2$, the Lean proof takes
$m=\max(N,16)$ and uses `OmegaMath.Combinatorics.Graph.GraphDistance.pathGraph_dist`
to compute distance $m+1$ between the first and last vertices of $P_{m+2}$.
The diameter is therefore at least $m+1$, and the order $m+2$ is at least $16$.
[Path formula](../D5/S3/Combinatorics/Graph/Distances/GraphDistance.lean#L61)

`PrintedNormalization.claim` quantifies first over one $f$ and its limit,
then over every finite connected simple graph of positive diameter with
decidable equality on vertices and every pair $(r,v)$ satisfying
`PrintedNormalization.IsUnitPerron G r v`. That predicate uses the frozen
`CographDistanceCotree.distanceMatrix`, which takes any simple graph and casts
`G.dist` on its native vertices to real entries. It requires a nonnegative
real eigenvalue, coordinate nonnegativity, unit squared norm, the matrix
eigenvector equation and equality of the eigenvalue with the spectral radius
of the complexified matrix. `PrintedNormalization.result` has type `¬ claim`
and refutes the printed statement. The §3.2 `escape-witness` basis is the
preregistered path construction with a unit Perron pair and the conflicting
coordinate-sum estimates.
[Distance matrix](../D5/S3/Combinatorics/SpectralGraph/CographDistanceCotree.lean#L27) · [Printed refutation](../D5/S3/Combinatorics/SpectralGraph/PerronDiameter/PrintedNormalization.lean#L112)

### Square-root denominator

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

## Falsifier

For each proposed $f$ with $f(d)\to0$, a path of sufficiently large diameter
violates the printed bound. A finite connected simple graph with a
nonnegative unit distance eigenvector for which
$S/\sqrt n<(1+f(d))/\sqrt2$, with $f$ as defined in the square-root
derivation, would falsify that estimate.

## Evidence

| Lean declaration | Statement it supplies |
| --- | --- |
| [`CoordinateBounds.sq_sum_lower_bound`](../D5/S3/Combinatorics/SpectralGraph/PerronDiameter/CoordinateBounds.lean#L24) | $2dS^2\ge(d+1)n+d-1$ for a symmetric real kernel with zero diagonal, the triangle inequality and off-diagonal entries in $[1,d]$ on a finite index type of cardinality $n\ge2$. The entry bounds imply $d\ge1$. |
| [`GraphEstimate.distance_eigenvector_sq_sum_lower_bound`](../D5/S3/Combinatorics/SpectralGraph/PerronDiameter/GraphEstimate.lean#L123) | The same squared inequality for `SimpleGraph.dist` on every finite connected simple graph of positive diameter. |
| [`GraphEstimate.diameterImprovement`](../D5/S3/Combinatorics/SpectralGraph/PerronDiameter/GraphEstimate.lean#L37) | The correction $f\colon\mathbb N\to\mathbb R$ defined by $f(0)=\sqrt2-1$ and $f(d)=\sqrt{1+1/d}-1$ for $d\ge1$. |
| [`GraphEstimate.distance_eigenvector_positive_vanishing_correction`](../D5/S3/Combinatorics/SpectralGraph/PerronDiameter/GraphEstimate.lean#L139) | One statement gives $f(k)>0$ for every $k\in\mathbb N$, $f(k)\to0$ as $k\to\infty$, and $(1+f(d))/\sqrt2\le S/\sqrt n$ on every finite connected simple graph, with equality when $d=0$. |

The estimate theorems assume a nonnegative unit vector and the pointwise
eigenvector equation for the stated kernel. The graph estimates therefore
apply to every unit Perron vector with the sign fixed in §2.3. The positive
estimate uses §3.2 `escape-witness` admission. Its proof uses the sum of the
products of the two nonnegative coordinate gaps in the squared estimate.
[PR #36610](https://github.com/the-omega-institute/trureturing/pull/36610)

## Triage

Theorem. The printed claim admits a path counterexample for every proposed
correction. The square-root form admits an explicit positive vanishing correction.

## ASSUMED-UNVERIFIED

The authors’ intended denominator for the unnumbered problem remains unverified.
