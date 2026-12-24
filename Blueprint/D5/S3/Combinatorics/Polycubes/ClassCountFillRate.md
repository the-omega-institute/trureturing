# Convex Class Counts for Rectangular Fill

## Abstract

Convex combinations of gap-class counts preserve the least L1 norm of the feasible direction hull.

Let L and R be the margins, let D be the nearest distance, and let k count the bilateral axes. AxisNumbering is the bijection from Fin(k) to the bilateral axes, and ClassNumbering is the bijection from class-position pairs to Fin(k). The n classes have sizes m and gaps g. The height H is twice D minus the base capacity. RequiredCapacity is the maximum of zero and the ceiling of half the sum of H and the total gap weight across the bilateral axes.

**Definition 1.1 (Convex hull of feasible counts).**

$$\forall (n : \mathbb{N}) (m, g : \operatorname{Fin}\left(n\right) \Rightarrow \mathbb{N}) (H : \mathbb{Z}), \operatorname{ClassCountHull}\left(m, g, H\right) = \operatorname{ConvexHull}\left(\operatorname{Counts}\left(m, g, H\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Polycubes/ClassCountFillRate.classCountHull` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Counts(m,g,H) consists of natural class counts, viewed in real coordinates. Each count lies between zero and its class size, and the sum of its products with the corresponding gaps reaches RequiredCapacity. The convex hull includes all real mean count vectors obtained by mixing these feasible counts.

**Theorem 1.2 (Projection and norm-attaining lift).**

$$\begin{aligned}\forall (d, k, n : \mathbb{N}) (L, R : \operatorname{Fin}\left(d\right) \Rightarrow \mathbb{N}) (m, g : \operatorname{Fin}\left(n\right) \Rightarrow \mathbb{N}) (D : \mathbb{N}), \\\forall (e : \operatorname{AxisNumbering}\left(L, R, k\right)) (beta : \operatorname{ClassNumbering}\left(m, k\right)), \\\operatorname{PositiveSizes}\left(m\right) \land \operatorname{MatchingGaps}\left(L, R, e, beta, g\right) \Rightarrow \\(\forall x \in \operatorname{Q}\left(L, R, D\right), \exists q \in \operatorname{C}\left(L, R, D, m, g\right), \operatorname{Totals}\left(x, q, L, R, e, beta, m\right) \land \operatorname{ClassCost}\left(m, q\right) \le \operatorname{NormOne}\left(x\right))\\\land (\forall q \in \operatorname{C}\left(L, R, D, m, g\right), \exists x \in \operatorname{Q}\left(L, R, D\right), \operatorname{Uniform}\left(x, q, L, R, e, beta, m\right) \land \operatorname{NormOne}\left(x\right) = \operatorname{ClassCost}\left(m, q\right))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ClassCountFillRate.rectangle_count_hull` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

PositiveSizes requires every class to be nonempty. MatchingGaps requires the axis at e(beta(j,i)) to have marginGap equal to g(j) for every class j and position i. Q is the convex hull of the original feasible direction vectors. C is the class count hull with the same margins and distance. The aligned coordinate A(x,j,i) is the original coordinate at e(beta(j,i)) multiplied by one when the right margin is at least the left margin and by minus one otherwise.

Totals means that the sum of A(x,j,i) over i equals 2q(j) minus m(j) for every j. Uniform means that every A(x,j,i) equals that same total divided by m(j). ClassCost is the sum over j of the absolute values of these totals. NormOne is the sum of absolute values over the original axis coordinates.

The original directions are carried to the aligned threshold signs by alignedSigns_mem and back by exists_originalSign in OrderedFillProbe. The weighted threshold depends on a sign vector only through its class totals. Every feasible integer count has a sign realization by assigning its positives to an initial segment of each class. Linear projection commutes with convex hull, as does the affine change between totals and mean counts. The triangle inequality gives contraction. Conversely, average independently over the permutations within each class. The average stays in the feasible hull, preserves the totals and makes every class uniform. Uniform coordinates give equality in the triangle inequality. The result includes classes with gap zero. The empty family corresponds to an empty bilateral-axis carrier by the class-position bijection. The proof uses the orbit averaging principle in [Boyd and Vandenberghe, Exercise 4.4](https://web.stanford.edu/~boyd/cvxbook/).

**Theorem 1.3 (Exact asymptotic fill rate from class counts).**

$$\begin{aligned}\forall (d, k : \mathbb{N}) (L, R : \operatorname{Fin}\left(d\right) \Rightarrow \mathbb{N}) (D : \mathbb{N}) (e : \operatorname{AxisNumbering}\left(L, R, k\right)), \\\operatorname{BilateralCount}\left(L, R\right) \le D \land \operatorname{FeasibleNonempty}\left(L, R, D\right) \Rightarrow\\\exists n, m, g, beta, \operatorname{Classes}\left(n, m, g, L, R, e, beta\right) \land \exists q \in \operatorname{C}\left(L, R, D, m, g\right),\\(\forall p \in \operatorname{C}\left(L, R, D, m, g\right), \operatorname{ClassCost}\left(m, q\right) \le \operatorname{ClassCost}\left(m, p\right)) \land \exists N, \operatorname{LeastTicks}\left(N, L, R, D\right) \land \operatorname{NormalizedTimingTendsTo}\left(N, D - \frac{\operatorname{BilateralCount}\left(L, R\right)}{2} + \frac{\operatorname{ClassCost}\left(m, q\right)}{2}\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ClassCountFillRate.compressed_fill_rate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

FeasibleNonempty is reachability by an original direction. Classes asserts strictly increasing gaps, positive sizes and MatchingGaps. The proof sorts by margin gap internally, then returns the class-position bijection in the supplied numbering. The classes come from MultiGapFill.multi_gap_fill. The projection and lift identify the two attained minima in rectangle_count_hull and ConvexFillRate.optimal_fill_rate, so either hull gives the same limit. LeastTicks means that for every positive width the tick is attainable and at most every attainable tick. The limit is the nearest distance minus half the bilateral axis count plus half the class minimum. NormalizedTimingTendsTo means N(w)/w converges to that rate as w tends to infinity.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/ClassCountFillRate.classCountHull`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/ClassCountFillRate.compressed_fill_rate`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/ClassCountFillRate.rectangle_count_hull`
- Dependency: [D5/S3/Combinatorics/Polycubes/ConvexFillRate](ConvexFillRate.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/MultiGapFill](MultiGapFill.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/OrderedFillProbe](OrderedFillProbe.md)
