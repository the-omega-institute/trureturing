---
slug: hou-zhao-2026-ternary-plane-code-range
bibkey: hou2026sumfreedom
doi: 10.48550/arXiv.2609.31489
url: https://arxiv.org/abs/2609.31489v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/SumFreeCodeDimensionRefutation.result
  - D5/S3/Arith/SumFreeCodeMinimumWeightRefutation.result
---

# Dimension and minimum weight of sum-free codes on the ternary plane

## Problem

Hou and Zhao ask the following in §4.2, printed p. 14 of v1, immediately after Theorem 4.6. [Hou–Zhao v1, p. 14](https://arxiv.org/pdf/2609.31489v1#page=14)

> If the dimension $k$ and the minimum weight $d$ of $C_s(f)$ depend on the sum-free function $f$, what are the ranges for $k$ and $d$?

Version 2 retains the original definition of $C_s(f)$ in (4.7) and Theorem 4.6 and omits the question paragraph. This dossier asks for the joint range at $(q,n,s)=(3,2,1)$, with every map $h:\mathbb F_3^2\to\mathbb F_3^2$ having nonzero vector sum on every affine line. This includes degenerate maps such as the norm map with one zero output coordinate. [Hou–Zhao v2, pp. 13–14](https://arxiv.org/pdf/2609.31489v2#page=13)

## Motivation

The dimension and minimum-weight refutations provide maps whose original codes have different parameters. A joint range determines which values occur together and, in particular, whether a five-dimensional code can have minimum weight five. [Preregistration #43215](https://github.com/the-omega-institute/trureturing/issues/43215) · [Dimension #14810](https://github.com/the-omega-institute/trureturing/issues/14810) · [Minimum weight #15094](https://github.com/the-omega-institute/trureturing/issues/15094)

## Gap

Write $h=(h_1,h_2)$. The original code $C_1(h)$ is the kernel of the five parity rows $1,x,y,h_1,h_2$ evaluated on all nine points, including the origin. Its dimension $k(h)$ is over $\mathbb F_3$. Its minimum weight $d(h)$ is the infimum in $\mathbb N\cup\{\infty\}$ of the Hamming weights of nonzero kernel words, with the empty infimum equal to $\infty$.

The exact statement is
$$
\forall k:\mathbb N,\ \forall d:\mathbb N\cup\{\infty\},\qquad
\left(\exists h:\mathbb F_3^2\to\mathbb F_3^2,\,
  \operatorname{SumFree}_1(h)\land k(h)=k\land d(h)=d\right)
\ \Longleftrightarrow\
\left((k,d)=(4,4)\lor(k,d)=(4,5)\lor(k,d)=(5,4)\right).
$$

## Route

The nine-dimensional word space and the five parity rows give $k(h)\ge4$ by rank–nullity. A word supported at one point fails the constant row. For two support points the constant row forces opposite coefficients, and the linear rows would identify the two points. For three support points the nonzero coefficients must all agree in $\mathbb F_3$. The linear rows force the sum of the three points to be zero, so the points form an affine line. The two function rows would force the vector sum of $h$ on that line to vanish. Thus every nonzero codeword has weight at least four.

Shorten by imposing zero on any $r$ coordinates. This loses at most $r$ dimensions and deletion of those coordinates preserves the remaining weights. If the shortened code has an $m$-dimensional subspace, its $3^m-1$ nonzero words contribute at least $(3^m-1)\delta$ in total when each has weight at least $\delta$. Each of the $9-r$ remaining coordinate functionals is nonzero on at most $2\cdot3^{m-1}$ words. Consequently
$$
(3^m-1)\delta\le (9-r)\,2\cdot3^{m-1}.
$$
For $(m,r,\delta)=(2,4,4)$ this excludes $k\ge6$. The choices $(3,1,6)$ and $(3,2,5)$ exclude $d\ge6$ and the simultaneous bounds $k\ge5,\ d\ge5$, respectively. These bounds give exhaustiveness.

For attainment, the split square $g(x,y)=(x^2,y^2)$ has dimension four. The word supported at $(0,0),(0,1),(1,0),(1,1)$ with respective coefficients $1,2,2,1$ has weight four and zero original syndrome. The square $F(x,y)=(x^2-y^2,2xy)$ in the quadratic extension with $t^2=-1$ has no nonzero kernel word of weight below five, so the exhaustive bound places it at $(4,5)$. The norm map $f(x,y)=(x^2+y^2,0)$ has dimension five and hence minimum weight four. Each of the three maps has nonzero sum on every affine line.

## Falsifier

An admissible map with a pair outside the displayed set would refute exhaustiveness. Failure of any listed witness to satisfy the line-sum or original-kernel conditions would invalidate its attainment argument. For the shortening step, a violation would require a shortened subspace with more nonzero coordinate evaluations than the column count permits, or a dimension loss exceeding the number of imposed zero coordinates.

## Evidence

The staged declaration `D5.S3.Arith.Additive.HouZhaoTernaryPlaneRange.ternary_plane_range` has the exact paired equivalence with Lean types `Nat` and `ENat`, using the existing `SumFree`, `codeDim`, and `minimumWeight`. The local parity bridge identifies the linear maps used for dimension and weight. The kernel checks the finite counts for the two- and three-dimensional shortening subspaces and the finite witness certificates. The staged ordinary-import check applies the theorem directly with the original definitions. Its saved axiom output lists `propext`, `Classical.choice`, and `Quot.sound` for the range theorem.

## Triage

This classification settles the fixed ternary-plane instance of the v1 range question. A classical source for the distance-five witness is Carlet, Ding and Yuan (2005), equation (7) and Theorem 7, via the extended trace-code dual. The ternary-plane proof establishes the witness bound by a finite certificate for the original kernel. [Carlet–Ding–Yuan](https://doi.org/10.1109/TIT.2005.847722)

## ASSUMED-UNVERIFIED

The bounded reading of both Hou–Zhao versions and the related code literature identified in the preregistration leaves wider publication and priority coverage unverified. [Preregistration #43215](https://github.com/the-omega-institute/trureturing/issues/43215)
