---
slug: whidden-2026-question-1-1
bibkey: whidden2026latticepoints
doi: 10.48550/arXiv.2612.21284
url: https://arxiv.org/abs/2612.21284v1
triage: theorem
motivation_gids:
  - D5/S0/Certificates/Geometry/WhiddenQuestion11Refutation.result
---

# Whidden’s Question 1.1 on interior lattice points

## Problem

> Question 1.1. Let $P_1,\ldots,P_s$ be integral polytopes, each containing interior lattice points. Let $0\leq\alpha_i\leq1$ for $i\in[s]$ with $\alpha_1+\cdots+\alpha_s=1$ such that the convex combination $P=\alpha_1P_1+\cdots+\alpha_sP_s$ is also an integral polytope. Does $P$ necessarily also contain an interior lattice point?

[Versioned question, §1, p. 1](https://arxiv.org/pdf/2612.21284v1#page=1)

## Motivation

An integral full-dimensional $d$-polytope has an interior lattice point exactly when its Ehrhart $h^*$-polynomial has degree $d$. The paper proves preservation in dimensions two and three and under a common unimodular inequality matrix. Question 1.1 asks for preservation without those restrictions. [Proposition 1.2 and Theorems 3.2, 4.1 and 5.3](https://arxiv.org/pdf/2612.21284v1#page=2)

## Gap

The Tier 1 preregistration specifies the exact question, the equal-weight pair in dimension six, and the endpoint hull, midpoint, and strict-interior obligations. Its bounded search and the independent source check located related results on hollow polytopes and Minkowski sums. The exact question had no matching resolution in those searches. Publication priority outside the searched sources remains unverified. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/44771) · [Related hollow-polytope classification](https://arxiv.org/abs/1101.4292) · [Related work on alcoved Minkowski sums](https://arxiv.org/abs/2501.17249v2)

## Route

The Lean definition `claim` universally quantifies over natural numbers $d,s$ with $s>0$, summands indexed by `Fin s` in `Fin d → ℝ`, and real weights in $[0,1]$ summing to one. A lattice point is the coordinatewise cast of an integer vector. Integrality is a nonempty finite lattice hull. The finite Minkowski combination is the set of sums $\sum_i w_i p_i$ with $p_i\in P_i$. The hypotheses require each input to be integral with an ambient interior lattice point and also require the combination to be integral. The conclusion asks for an ambient interior lattice point of that combination. The Lean theorem `result : Not claim` applies the universal claim to $d=6$, $s=2$ and weights $1/2,1/2$.

For $a\in\{0,1,2\}$ define $Q_a\subseteq\mathbb R^6$ in coordinates $(t,z,x_1,x_2,y_1,y_2)$ by the rational inequalities

$$
\begin{gathered}
0\leq t\leq4,\qquad t\leq2z\leq t+2,\qquad x_1,x_2,y_1,y_2\geq0,\\
x_1+x_2\leq t+a,\qquad y_1+y_2\leq6-t-a.
\end{gathered}
$$

At fixed $t$ the section has interval $t/2+[0,1]$ and standard triangles scaled by $t+a$ and $6-t-a$. Normalize the interval and triangles by simplex coordinates, with an arbitrary simplex representative at a zero triangle scale. With the parameters fixed, the point depends affinely on $t$. Each point therefore interpolates between points on the $t=0$ and $t=4$ sections. At those heights, the image of every product of simplex vertices has integral coordinates. Conversely every such image satisfies the defining inequalities, and those inequalities define a convex set. Thus $Q_a$ is the convex hull of a nonempty finite lattice set.

Averaging the defining inequalities gives $(Q_0+Q_2)/2\subseteq Q_1$. For a point in $Q_1$, use its height and normalized simplex coordinates in $Q_0$ and $Q_2$. The section formula is affine in $a$ when the height and coordinates are fixed, so these lifts average to the original point. This proves equality.

## Falsifier

The points $c_a=(3-a,(4-a)/2,1,1,1,1)$ admit open balls of sup radius $1/4$ in $Q_a$ for $a=0,1,2$. In particular, $c_0=(3,2,1,1,1,1)$ and $c_2=(1,1,1,1,1,1)$ are interior lattice points, while $c_1=(2,3/2,1,1,1,1)$ certifies full dimension for the midpoint. Ambient and relative interiors agree for all three polytopes.

At an interior point, sufficiently small perturbations of $z$ in both directions and of the triangle coordinates in the appropriate direction force strict inequalities for the slab, nonnegativity, and the two triangle sum bounds. If all coordinates are integral, each triangle contains two positive integer coordinates. Its integer scale must therefore be at least three. Since the scales sum to six, $t+a=3$. The strict slab gives $2z=t+1$. For $a=1$ this forces $t=2$ and $2z=3$, which is impossible over the integers. Thus the integral midpoint $Q_1$ is hollow.

## Evidence

The Lean result proves the closed negation using the integral endpoint hulls, exact midpoint equality, two interior lattice witnesses and the parity obstruction. The axiom closure is `Classical.choice`, `Quot.sound` and `propext`. [Library note](../Library/Convexity/whidden2026latticepoints.md)

### Classical consequence for Conjecture 1.3

The same construction gives classical counterexamples to the three statements of Conjecture 1.3 in v1. These deductions use the geometric certificate and Proposition 1.2 and are recorded here as classical arguments. [Conjecture 1.3](https://arxiv.org/pdf/2612.21284v1#page=2) · [Proposition 1.2](https://arxiv.org/pdf/2612.21284v1#page=1)

For (i), use the common integral matrix whose ten rows are the normals in the displayed inequalities, all written with $\leq$. Its right-hand side is $b_a=(0,4,0,2,0,0,0,0,a,6-a)$. The inequalities give bounded sets whenever feasible, because they bound $t$, then $z$, and then each nonnegative triangle coordinate. Each row supports each $Q_a$. The endpoint height rows are attained at $t=0,4$. At $t=2$ the slab bounds and the four nonnegativity bounds are attained using interval endpoints and zero coordinates, and each triangle sum bound is attained at a scaled simplex vertex. All three $b_a$ therefore lie in $S(A)$ and $b_1=(b_0+b_2)/2$. The endpoints have degree six. The midpoint is hollow, and $2c_1=(4,3,2,2,2,2)$ is integral and interior to $2Q_1$, so its codegree is two and its degree is five. This violates relative convexity of $S^{\geq6}(A)$.

For (ii), the exact Minkowski midpoint gives the violation directly. For (iii), any translate of $Q_1$ that is integral must be by a lattice vector. Indeed, a vertex and its translated vertex are both integral and their difference is the translation vector. A lattice translation preserves hollowness. The endpoints already satisfy the two properties up to translation, and their midpoint is integral up to translation and hollow in every integral translate.

## Triage

The six-dimensional construction refutes Question 1.1. The final Scribe associates its Lean theorem with that question. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/44771)

## ASSUMED-UNVERIFIED

Priority beyond the bounded literature search remains unverified. The deductions for Conjecture 1.3 are classical, with the exact support arithmetic and doubled interior witness independently checked.
