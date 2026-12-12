# Convex hulls of Fibonacci partition counts

## Abstract

At i = 9 the full Fibonacci partition graph reaches height eight, whereas the points specified in Conjecture 9.1 of arXiv v13 have height at most seven.

**Definition 1.1 (Conjecture 9.1 with the arXiv v13 cutoff).**

$$\begin{aligned}&\forall i \in \mathbb{N},\; 7 < i \Rightarrow \left(\operatorname{conv}_{\mathbb{R}}\right)\left(\left\{(n,F\left(\operatorname{toNat}\left(n\right)\right)) \mid n\in\mathbb{Z}, f_{i}-1 \le n \le f_{i+1}-1\right\}\right) = \left(\operatorname{conv}_{\mathbb{R}}\right)\left(\left\{(n,F\left(\operatorname{toNat}\left(n\right)\right)) \mid n \in D_{i}\right\}\right)\\&\text{where}\\&f_{i} = \operatorname{Nat.fib}\left(i+1\right)\\&F\left(n\right) = \left|\left\{S \mid S\in\operatorname{Finset}\left(\mathbb{N}_{\ge1}\right), \sum_{j\in S}\,f_{j} = n\right\}\right|,\quad n\in\mathbb{N}\\&Q_{i} = \left\{q \mid q\in\mathbb{N}, 1 \le q \le \left\lfloor\frac{i}{2}\right\rfloor-2\right\}\\&\left(\rho_{i}\right)\left(n\right) = f_{i+2}-2-n\\&\left(b_{1}\right)\left(i, q\right) = f_{i}-1+\left(f_{q}\right)^{2}\\&\left(b_{2}\right)\left(i, q\right) = f_{i}-1+f_{q}\cdot f_{q+1}+2\cdot\left(-1\right)^{q+1}\\&\left(B_{r}\right)\left(i\right) = \left\{\left(b_{r}\right)\left(i, q\right) \mid q \in Q_{i}\right\}\cup\left\{\left(\rho_{i}\right)\left(\left(b_{r}\right)\left(i, q\right)\right) \mid q \in Q_{i}\right\},\quad r\in\left\{1, 2\right\}\\&D_{i} = \left\{f_{i}-1, f_{i+1}-1\right\}\cup\left(B_{1}\right)\left(i\right)\quad\text{if}\quad i \bmod 2 = 1\\&D_{i} = \left\{f_{i}-1, f_{i+1}-1\right\}\cup\left(B_{1}\right)\left(i\right)\cup\left(B_{2}\right)\left(i\right)\quad\text{if}\quad i \bmod 2 = 0\end{aligned}$$

*Formalization.* `D5/S1/Digit/WeinsteinPartitions/ConvexHullRefutation.claim` (`✓ std3`).

*Citation.* F. V. Weinstein (2018). *Notes on Fibonacci Partitions*. URL: <https://arxiv.org/html/math/0307150v13#S9.Thmtheorem1>.

*Commentary.*

Write f(i) = Nat.fib (i + 1), so f(0) = f(1) = 1. The count F(n) is the number of finite sets of indices j ≥ 1 whose Fibonacci weights sum to n. A set records each unordered partition once. The domain interval(i) is the closed integer interval with endpoints L = f(i) − 1 and R = f(i + 1) − 1. The image map point sends an integer n to (n, F(n.toNat)) in the real plane.

For r = 1 or 2, B_r(i) consists of b_r(i,q) and its reflection ρ_i(b_r(i,q)) for every natural q from 1 through floor(i/2) − 2. Here b_1(i,q) = L + f(q)^2, b_2(i,q) = L + f(q)f(q+1) + 2(−1)^(q+1), and ρ_i(n) = f(i+2) − 2 − n. The set displayed(i) contains L, R, and B_1(i) for odd i. For even i it also contains B_2(i). All these abscissas lie in interval(i), which contains only positive integers when i > 7. On this range n.toNat preserves n.

**Theorem 1.2 (A separating half-plane at i = 9).**

$$\begin{aligned}&\neg \left(\forall i \in \mathbb{N},\; 7 < i \Rightarrow \left(\operatorname{conv}_{\mathbb{R}}\right)\left(\left\{(n,F\left(\operatorname{toNat}\left(n\right)\right)) \mid n\in\mathbb{Z}, f_{i}-1 \le n \le f_{i+1}-1\right\}\right) = \left(\operatorname{conv}_{\mathbb{R}}\right)\left(\left\{(n,F\left(\operatorname{toNat}\left(n\right)\right)) \mid n \in D_{i}\right\}\right)\right)\\&\text{where}\\&f_{i} = \operatorname{Nat.fib}\left(i+1\right)\\&F\left(n\right) = \left|\left\{S \mid S\in\operatorname{Finset}\left(\mathbb{N}_{\ge1}\right), \sum_{j\in S}\,f_{j} = n\right\}\right|,\quad n\in\mathbb{N}\\&Q_{i} = \left\{q \mid q\in\mathbb{N}, 1 \le q \le \left\lfloor\frac{i}{2}\right\rfloor-2\right\}\\&\left(\rho_{i}\right)\left(n\right) = f_{i+2}-2-n\\&\left(b_{1}\right)\left(i, q\right) = f_{i}-1+\left(f_{q}\right)^{2}\\&\left(b_{2}\right)\left(i, q\right) = f_{i}-1+f_{q}\cdot f_{q+1}+2\cdot\left(-1\right)^{q+1}\\&\left(B_{r}\right)\left(i\right) = \left\{\left(b_{r}\right)\left(i, q\right) \mid q \in Q_{i}\right\}\cup\left\{\left(\rho_{i}\right)\left(\left(b_{r}\right)\left(i, q\right)\right) \mid q \in Q_{i}\right\},\quad r\in\left\{1, 2\right\}\\&D_{i} = \left\{f_{i}-1, f_{i+1}-1\right\}\cup\left(B_{1}\right)\left(i\right)\quad\text{if}\quad i \bmod 2 = 1\\&D_{i} = \left\{f_{i}-1, f_{i+1}-1\right\}\cup\left(B_{1}\right)\left(i\right)\cup\left(B_{2}\right)\left(i\right)\quad\text{if}\quad i \bmod 2 = 0\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Digit/WeinsteinPartitions/ConvexHullRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/weinstein-2018-v13-conjecture-9-1-convex-hull` (refuted) by `D5/S1/Digit/WeinsteinPartitions/ConvexHullRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"weinstein-2018-v13-conjecture-9-1-convex-hull","declaration_gid":"D5/S1/Digit/WeinsteinPartitions/ConvexHullRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* F. V. Weinstein (2018). *Notes on Fibonacci Partitions*. URL: <https://arxiv.org/html/math/0307150v13#S9.Thmtheorem1>.

*Commentary.*

At i = 9, the endpoints are 54 and 88, the cutoff gives q = 1, 2, and the odd branch adds B_1(9) to the endpoints. Its base abscissas are 54 + 1^2 = 55 and 54 + 2^2 = 58. Reflection n ↦ 142 − n gives 87 and 84, respectively. In increasing order the six displayed abscissas are 54, 55, 58, 84, 87, 88 and their heights are 1, 5, 7, 7, 5, 1. The full graph also contains (63, 8).

For each n, any part of a partition has weight f(j) ≤ n, since all weights are nonnegative. The inequality j ≤ f(j) also bounds its index by n. Thus the partitions are exactly the subsets of the eligible indices 1 ≤ j ≤ n with f(j) ≤ n whose weights sum to n. For the seven inputs here the counts are the coefficients at their respective degrees in the product of (1 + x^a) over the parts a = 1, 2, 3, 5, 8, 13, 21, 34, 55. The next part is 89. The Lean proof uses the equivalent finite subset enumeration to bound each displayed height by seven and compute F(63) = 8.

The convex half-plane y ≤ 7 contains every displayed point and therefore its convex hull. The full hull contains (63, 8) by inclusion of the generating graph in its hull. Since the displayed points lie in the full graph, the containment of hulls is strict at i = 9, contradicting the universal equality.

## References

- Truth anchor: `D5/S1/Digit/WeinsteinPartitions/ConvexHullRefutation.claim`
- Truth anchor: `D5/S1/Digit/WeinsteinPartitions/ConvexHullRefutation.result`
