# Moreira–Versteegen Question 9.5

## Abstract

Two colors suffice for each prescribed divergent growth function, but every fixed coloring fails for some divergent growth function.

**Theorem 1.1 (A two-coloring for each divergent growth function).**

$$\forall H \in \mathbb{N}^{+} \to \mathbb{N}^{+},\; \operatorname{lim}_{N \in \mathbb{N}^{+}, N\to\infty} H\left(N\right) = \infty \Rightarrow (\exists chi \in \mathbb{N} \to \operatorname{Fin}\left(2\right),\; (\forall i \in \operatorname{Fin}\left(2\right),\; \exists x \in \mathbb{N},\; 0 < x \land chi\left(x\right) = i) \land (\forall i \in \operatorname{Fin}\left(2\right),\; \forall B \in \operatorname{Set}\left(\mathbb{N}\right),\; \forall C \in \operatorname{Set}\left(\mathbb{N}\right),\; (\exists a \in \mathbb{N},\; \exists b \in \mathbb{N},\; a \in B \land \left(b \in B \land a < b\right)) \Rightarrow \left(B + C \subseteq \{x : \mathbb{N} \mid chi\left(x\right) = i\} \Rightarrow (\forall delta \in \mathbb{R},\; 0 < delta \Rightarrow (\forall K \in \mathbb{N}^{+},\; \exists N \in \mathbb{N}^{+},\; K \le N \land \frac{\operatorname{card}\left(\operatorname{inter}\left(C, \operatorname{Icc}\left(1, N\right)\right)\right)}{H\left(N\right)} < delta))\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Additive/MoreiraVersteegen/TwoColor.question_9_5` (`✓ std3`). ∎

*Resolves.* `Problems/moreira-versteegen-2026-question-9-5` (proved) by `D5/S3/Arith/Additive/MoreiraVersteegen/TwoColor.question_9_5`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"moreira-versteegen-2026-question-9-5","declaration_gid":"D5/S3/Arith/Additive/MoreiraVersteegen/TwoColor.question_9_5","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Joel Moreira and Leo Versteegen (2026). *Growth rates for infinite sumsets in sets with positive density*. DOI: [10.48550/arXiv.2612.30790](https://doi.org/10.48550/arXiv.2612.30790). URL: <https://arxiv.org/abs/2612.30790v1>.

*Commentary.*

Question 9.5 in arXiv:2612.30790v1, p. 17, asks whether a partition into two colors can replace the three-coloring deduced immediately before it from Theorem 1.3. That theorem first fixes a positive-natural function H tending to infinity. The displayed theorem retains this quantifier order and permits nonmonotone H. The coloring has domain ℕ and palette Fin 2, and each color occurs at a positive integer. Restrict its fibers to positive integers for the source partition. The formal statement strengthens the published question by allowing arbitrary subsets B and C of ℕ whenever B contains at least two distinct elements. Either summand may contain zero. Here B+C denotes the full sumset. The published question is the special case of positive sets with B of cardinality two.

Use MoreiraVersteegen.sourceGrowthZero from InfiniteAssembly for Equation (2). Its numerator counts C in the closed prefix [1,N]. For each positive real delta and each positive integer K it requires a positive index N at least K where the real quotient is strictly below delta. This is equivalent to lower limit zero for the nonnegative quotient, including the case in which a lower limit could be infinite.

For each stage k starting at zero, set its gap d(k) to one plus the first coordinate of Nat.unpair k. Every positive gap recurs cofinally, by the indices Nat.pair(d−1,j). Begin with T(0)=0. Use divergence to choose N(k)>T(k) with H(N(k))≥(k+1)(T(k)+1), and set T(k+1)=N(k)+k+1. The endpoints are strictly increasing and cofinal, and the half-open stages (T(k), T(k+1)] partition the positive integers. On the stage T(k)<x≤T(k+1), assign the parity of floor(x/d(k)). Stage zero has gap one and contains both 1 and 2, so the construction gives both colors on the positive integers.

Fix a monochromatic sumset B+C and choose a,b in B with a<b. At a stage with d(k)=b−a and b≤k+1, every T(k)<c≤N(k) places both a+c and b+c in that stage, including its right endpoint. The two floor quotients differ by one, so the colors differ. A monochromatic B+C therefore has at most T(k) members of C in [1,N(k)]. The ratio is at most T(k)/((k+1)(T(k)+1)), which is strictly below 1/(k+1). Given a tolerance and an index threshold, choose a matching stage beyond both the threshold and b and large enough that 1/(k+1) is below the tolerance. The test index exceeds T(k)≥k, giving the required cofinal smallness for every eligible pair in either color.

**Theorem 1.2 (Every fixed two-coloring fails for some divergent growth function).**

$$\forall chi \in \mathbb{N} \to \operatorname{Fin}\left(2\right),\; \exists H \in \mathbb{N}^{+} \to \mathbb{N}^{+},\; \exists i \in \operatorname{Fin}\left(2\right),\; \exists B \in \operatorname{Set}\left(\mathbb{N}\right),\; \exists C \in \operatorname{Set}\left(\mathbb{N}\right),\; \operatorname{lim}_{N \in \mathbb{N}^{+}, N\to\infty} H\left(N\right) = \infty \land \left(B \subseteq \operatorname{Ici}\left(1\right) \land \left(C \subseteq \operatorname{Ici}\left(1\right) \land \left(\operatorname{ncard}\left(B\right) = 2 \land \left((B = \{1,2\} \lor B = \{1,3\}) \land \left(\operatorname{Infinite}\left(C\right) \land \left(B + C \subseteq \{x : \mathbb{N} \mid chi\left(x\right) = i\} \land \left(\left(\neg (\forall delta \in \mathbb{R},\; 0 < delta \Rightarrow (\forall K \in \mathbb{N}^{+},\; \exists N \in \mathbb{N}^{+},\; K \le N \land \frac{\operatorname{card}\left(\operatorname{inter}\left(C, \operatorname{Icc}\left(1, N\right)\right)\right)}{H\left(N\right)} < delta))\right) \land \operatorname{lim}_{N \in \mathbb{N}^{+}, N\to\infty} \frac{\operatorname{card}\left(\operatorname{inter}\left(C, \operatorname{Icc}\left(1, N\right)\right)\right)}{H\left(N\right)} = 1\right)\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Additive/MoreiraVersteegen/TwoColor.question_9_5_fixed_coloring_fails` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Joel Moreira and Leo Versteegen (2026). *Growth rates for infinite sumsets in sets with positive density*. DOI: [10.48550/arXiv.2612.30790](https://doi.org/10.48550/arXiv.2612.30790). URL: <https://arxiv.org/abs/2612.30790v1>.

*Commentary.*

For any fixed coloring of ℕ into Fin 2, the theorem exhibits a divergent positive-natural H, a color i, and two sets B,C of positive integers. The first summand has cardinality two and is either {1,2} or {1,3}. The second summand C is infinite, and B+C is contained in the color-i fiber. The witnesses violate sourceGrowthZero C H, and the same closed-prefix quotient converges to one.

If infinitely many positive shifts c give the same color to 1+c and 2+c, take gap one. Otherwise those equal adjacent pairs occur only finitely often and the coloring alternates on a tail. Then 1+c and 3+c have equal colors for all sufficiently large c, giving gap two. An infinite subset of the equal-color shifts belongs to one of the two colors. For the resulting gap d and color i take B={1,1+d} and let C consist of all positive c for which both sums have color i.

The count q(N) of C in [1,N] tends to infinity, since every finite subset of the infinite C fits into a sufficiently long closed prefix. Take H(N)=q(N)+1. This function is positive and divergent, while q(N)/(q(N)+1) tends to one. The ratio is eventually greater than 1/2, which contradicts the cofinal smallness in Equation (2). Thus a coloring chosen before H cannot work for every divergent H.

## References

- Truth anchor: `D5/S3/Arith/Additive/MoreiraVersteegen/TwoColor.question_9_5`
- Truth anchor: `D5/S3/Arith/Additive/MoreiraVersteegen/TwoColor.question_9_5_fixed_coloring_fails`
- Dependency: [D5/S3/Arith/Additive/MoreiraVersteegen/InfiniteAssembly](InfiniteAssembly.md)
