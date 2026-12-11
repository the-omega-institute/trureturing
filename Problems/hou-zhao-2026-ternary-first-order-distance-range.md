---
slug: hou-zhao-2026-ternary-first-order-distance-range
bibkey: hou2026sumfreedom
doi: 10.48550/arXiv.2609.31489
url: https://arxiv.org/abs/2609.31489v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/SumFreeCodeDimensionRefutation.result
  - D5/S3/Arith/SumFreeCodeMinimumWeightRefutation.result
---

# Minimum weight of ternary first-order sum-free codes

## Problem

Hou and Zhao ask in §4.2, printed p. 14 of v1, immediately after Theorem 4.6. [Hou–Zhao v1, p. 14](https://arxiv.org/pdf/2609.31489v1#page=14)

> If the dimension $k$ and the minimum weight $d$ of $C_s(f)$ depend on the sum-free function $f$, what are the ranges for $k$ and $d$?

Version 2 retains the original code in (4.7) and Theorem 4.6 and omits the question paragraph. This dossier determines the minimum-weight range for $q=3$, $s=1$ and every $n\ge 2$, and gives the dimension whenever the minimum weight is at least five. [Hou–Zhao v2, pp. 13–14](https://arxiv.org/pdf/2609.31489v2#page=13)

## Motivation

The independence refutations give different parameter values and the ternary-plane dossier classifies the pairs in dimension two. The general first-order distance range asks which minimum weights occur in every admissible input dimension. It also asks what minimum weight at least five forces about the original kernel dimension. [Preregistration #43254](https://github.com/the-omega-institute/trureturing/issues/43254) · [Ternary-plane range dossier](hou-zhao-2026-ternary-plane-code-range.md)

## Gap

For $V=\mathbb F_3^n$ and $f:V\to V$, the original $C_1(f)$ is the kernel of the parity map $H_f$ with rows $1,x_1,\ldots,x_n,f_1,\ldots,f_n$ evaluated at all $3^n$ points. Write $k(f)=\dim_{\mathbb F_3} C_1(f)$ and take $d(f)$ to be the infimum of the nonzero codeword weights in $\mathbb N\cup\{\infty\}$. First-order sum-freedom requires a nonzero vector sum on every affine line.

For every $n\ge 2$ and every $d\in\mathbb N\cup\{\infty\}$,
$$
\left(\exists f:V\to V,\,\operatorname{SumFree}_1(f)\land d(f)=d\right)
\Longleftrightarrow (d=4\lor d=5).
$$
The companion statement holds for every natural $n$ and every map $f:V\to V$:
$$
5\le d(f)\Longrightarrow k(f)=3^n-2n-1.
$$
The threshold includes infinity for the zero code. The dimension identity uses natural-number subtraction.

## Route

Write $N=3^n$. The constant and input rows exclude weights one and two. At weight three the constant row forces equal nonzero ternary coefficients. The input rows force the three support points to sum to zero, hence to lie on an affine line. The output rows would force the sum of $f$ on that line to vanish.

The ball of radius two on $m$ ternary coordinates has size $1+2m+4\binom{m}{2}=1+2m^2$. When the minimum weight is at least five, the syndrome map is injective on this ball for $m=N$, because two such words differ in at most four positions. Its image therefore has more than $N^2=3^{2n}$ elements and the parity rank is $2n+1$. Rank–nullity gives the dimension consequence.

If the minimum weight were at least six, remove one position and extend words on the remaining $N-1$ positions by zero. Compare their syndromes modulo the span of the removed column, which is nonzero by the constant row. A collision of distinct words of weight at most two would give a nonzero kernel word of weight at most five by correcting in the removed position. The quotient has dimension at most $2n$, giving $1+2(N-1)^2\le N^2$. For $N\ge 9$ the reverse inequality is strict.

The coordinatewise square map is sum-free because the line sum in direction $v$ is the vector of negative coordinate squares of $v$. On two coordinate axes its signed rectangle has weight four and zero original syndrome. For the other endpoint, choose a ternary linear identification of $V$ with $\mathbb F_{3^n}$ and use squaring in that field. Its line sum is $-v^2$. A weight-four kernel word would have two positive and two negative coefficients after scaling. The two pairs of support points then have the same sum and sum of squares, hence the same product since two is invertible. They are roots of the same monic quadratic and share a point, contradicting support distinctness.

## Falsifier

A sum-free map in any input dimension $n\ge 2$ with a distance outside the displayed pair would refute exhaustiveness. An input dimension with no map attaining one of the endpoints would refute attainment. An original code with minimum weight at least five whose rank is below $2n+1$ would refute the dimension claim and would require a collision among the radius-two syndromes.

## Evidence

The Lean owner `D5.S3.Arith.Additive.HouZhaoFirstOrderRange` states the equivalence as `houZhaoFirstOrderRange` and the dimension consequence as `houZhaoFirstOrderDimensionAtLeastFive`. Both use the source minimum-weight definition and the companion uses the source kernel dimension. The parity bridge identifies the finite-field and ternary source parity maps. The axiom closures consist of `propext`, `Classical.choice` and `Quot.sound`.

## Triage

The equivalence resolves the ternary first-order minimum-weight part of the v1 question for every admissible dimension. For every map with minimum weight at least five, the dimension is determined. The joint range at distance four in general dimensions remains outside this classification. The finite-field square construction has a classical counterpart in the extended trace-code dual of Carlet, Ding and Yuan, equation (7) and Theorem 7. [Carlet–Ding–Yuan](https://doi.org/10.1109/TIT.2005.847722)

## ASSUMED-UNVERIFIED

Publication priority for the exact parameter range remains unverified after the source and related-work search recorded in the preregistration. [Preregistration #43254](https://github.com/the-omega-institute/trureturing/issues/43254)
