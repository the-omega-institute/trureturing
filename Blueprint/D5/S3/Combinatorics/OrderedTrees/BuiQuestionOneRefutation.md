# Exact power order for bilinear tree growth

## Abstract

A nonnegative two-dimensional bilinear product with positive seed has an attained maximum over all bracketings and exponential growth rate one. Its dyadic maxima rule out every eventual two-sided power order.

**Definition 1.1 (Bui's Question 1).**

$$\begin{aligned}&\forall d\in \mathbb{N}, C\in \mathbb{R}^{d\times d\times d}, s\in \mathbb{R}^{d},\\&(d>0\land (\forall k\in I\left(d\right), 0<s\left(k\right))\land (\forall k,i,j\in I\left(d\right), 0\le C\left(k, i, j\right)))\longrightarrow \exists g:\mathbb{N}\to \mathbb{R}, \lambda\in \mathbb{R},\\&\quad M\left(C, s, g\right)\land \lim_{n\to \infty}g\left(n\right)^{\frac{1}{n}} = \lambda\land (\exists r,a,b\in \mathbb{R},\\&\quad\quad0<a\land 0<b\land (\forall n\in \mathbb{N}, n>0\longrightarrow an^{r}\lambda^{n}\le g\left(n\right)\le bn^{r}\lambda^{n}))\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/OrderedTrees/BuiQuestionOneRefutation.claim` (`✓ std3`).

*Citation.* Vuong Bui (2024). *Growth of bilinear maps II: Bounds and orders*. URL: <https://arxiv.org/abs/2110.15060v4>.

*Commentary.*

For a positive dimension d, index coordinates by I(d), the integers from zero through d − 1. The seed s has strictly positive entries. Each entry of the coefficient tensor C is nonnegative. For input vectors x and y, output coordinate k is the sum of C(k,i,j) x(i) y(j) over i and j in I(d).

A full ordered binary tree places s at each leaf and applies the product in left-to-right order at every internal node. Let A(C,s,n) be the set of all coordinates of all root values on n leaves. The predicate M(C,s,g) says that for every positive n, g(n) belongs to A(C,s,n) and bounds every element of that set from above. The limit fixes the rate λ. Question 1 asks for positive constants a and b and a single real exponent r, independent of n, that satisfy both inequalities.

**Theorem 1.2 (Dyadic maxima refute the power comparison).**

$$\neg \left[\begin{aligned}&\forall d\in \mathbb{N}, C\in \mathbb{R}^{d\times d\times d}, s\in \mathbb{R}^{d},\\&(d>0\land (\forall k\in I\left(d\right), 0<s\left(k\right))\land (\forall k,i,j\in I\left(d\right), 0\le C\left(k, i, j\right)))\longrightarrow \exists g:\mathbb{N}\to \mathbb{R}, \lambda\in \mathbb{R},\\&\quad M\left(C, s, g\right)\land \lim_{n\to \infty}g\left(n\right)^{\frac{1}{n}} = \lambda\land (\exists r,a,b\in \mathbb{R},\\&\quad\quad0<a\land 0<b\land (\forall n\in \mathbb{N}, n>0\longrightarrow an^{r}\lambda^{n}\le g\left(n\right)\le bn^{r}\lambda^{n}))\end{aligned}\right]$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/OrderedTrees/BuiQuestionOneRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/bui-2024-bilinear-growth-question-1` (refuted) by `D5/S3/Combinatorics/OrderedTrees/BuiQuestionOneRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"bui-2024-bilinear-growth-question-1","declaration_gid":"D5/S3/Combinatorics/OrderedTrees/BuiQuestionOneRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Vuong Bui (2024). *Growth of bilinear maps II: Bounds and orders*. URL: <https://arxiv.org/abs/2110.15060v4>.

*Commentary.*

Use seed (1,1) and multiply (x,y) by (u,v) to obtain (xu, xu + (yu + xv)/2). The output tensors have C(0,0,0) and C(1,0,0) equal to one, C(1,0,1) and C(1,1,0) equal to one half, and all other coefficients zero.

Every first coordinate remains one. Each second coordinate is at least one and an internal node adds one to the mean of its child scores. There is a bracketing on every positive number of leaves, and each of these bracketings has height bounded by its leaf count. The finite collection of eligible trees therefore attains the maximum, with the second coordinate attaining the coordinate maximum on every tree.

For subtrees with p and q leaves, the inequality 4pq ≤ (p+q)² shows that the logarithmic upper bounds on the two child scores give the upper bound 1 + log₂(p+q) at the parent. The complete tree of height k has 2^k leaves and score k + 1, attaining the bound. The weaker bounds 1 ≤ g(n) ≤ n squeeze the nth roots to one.

An exponent r ≤ 0 would bound the dyadic maxima uniformly. For r > 0 the logarithm is little-o of x^r, so along n = 2^k the ratio (k+1)/n^r tends to zero. Thus the positive lower constant fails for every positive r, even if both estimates are only required eventually.

## References

- Truth anchor: `D5/S3/Combinatorics/OrderedTrees/BuiQuestionOneRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/OrderedTrees/BuiQuestionOneRefutation.result`
