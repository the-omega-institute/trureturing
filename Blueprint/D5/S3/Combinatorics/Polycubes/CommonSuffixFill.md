# Common Suffix Minima for Rectangular Fill

## Abstract

A common feasible suffix-minimum vector gives an exact ordered probe with at most one jump.

**Theorem 1.1 (Greedy tests and the attained optimum).**

$$\begin{aligned}\exists n, m, g, beta, u, \operatorname{Classes}\left(n, m, g, e, beta\right) \land \operatorname{Minima}\left(u\right)\\\land (\forall j \le n, \forall c, \operatorname{u}\left(j\right) \le c \Leftrightarrow \operatorname{Feasible}\left(\operatorname{Top}\left(j, c\right)\right))\\\land \operatorname{Fits}\left(pstar\right) \land (\operatorname{Common}\left(u\right) \Leftrightarrow \operatorname{Feasible}\left(pstar\right))\\\land (\operatorname{Feasible}\left(pstar\right) \Rightarrow \exists a \le n, \operatorname{Largest}\left(a\right) \land (\forall r, \operatorname{P}\left(r\right) = \operatorname{V}\left(r, a\right) \land \operatorname{Attains}\left(r, a, \operatorname{V}\left(r, a\right)\right)\\ \land (\forall t, \operatorname{Fill}\left(r, t\right) \Leftrightarrow 2(r+1)D+\operatorname{V}\left(r, a\right) \le 2t+Kr)))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/CommonSuffixFill.common_suffix_fill` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix natural left and right margins in the wall-free rectangular whole-source model. The sign family at nearest distance D is nonempty. D is at least the number K of bilateral axes, and the input bijection e : Fin K ≃ Axis lists those axes in nondecreasing absolute margin-gap order. A separate bijection beta : Σ j : Fin n, Fin (m j) ≃ Fin K groups the same ordered axes into nonempty equal-gap classes, with strictly increasing gaps g and marginGap(e(beta(j,i))) = g(j). The construction keeps the given order within each class. The baseline C sums both margins on bilateral axes and twice the larger margin on the other axes. Set H = 2D − C and T = max(0, ceil((H + sum_j g(j)m(j))/2)).

Feasible(p) says that each positive count is at most its class size and the weighted sum of the positive counts reaches T. A positive sign selects the larger margin, taking the right orientation on a tie. Let u(j) be the attained minimum of the positive suffix count from j onward. Minima(u) states both attainment and the lower bound for every j from zero through n. Top(j,c) takes all earlier axes and min(c, suffix-size) of the heaviest suffix axes, then tests the same capacity condition. The candidate p star has entries u(j) minus u(j+1). Fits(p star) gives its class size bounds. Common is the existence of a feasible vector that attains all the u values, and the one-boundary conclusion is conditional on Feasible(p star).

Put S(j) equal to twice u(j) minus the number of axes in its suffix. Largest(a) means that a is a boundary from zero through n maximizing S. The same boundary works for every natural radius r. Let b be the parity remainder of r modulo two. The value V(r,a) is b times S(0) plus (r minus b) times S(a). The score P(r) maximizes the minimum sign dot product over all fine probes, taking the minimum over feasible signs. Attains(r,a,V) means that an actual fine probe attains V with aligned coordinates b in the classes before a and r in the others. If R is at least L, an aligned coordinate y gives fine index (r−y)/2. Otherwise the index is (r+y)/2. Fill(r,t) means that a whole-source family with the prescribed margins and exact nearest distance D fills the target of width r+1 by the natural tick t.

Each independent suffix minimum can be found by the heaviest-axis test. Among count vectors satisfying the class bounds and the cap of c axes on the given suffix, filling the prefix and taking the min(c, suffix-size) heaviest suffix axes maximizes the weight by cumulative-count comparison. In comparing adjacent minima, an attaining vector at either cut bounds the change by the size of the intervening class. Taking differences therefore gives the only possible common vector. It is a witness exactly when its capacity suffices.

For a common vector, put its positive signs at the lowest indices in each class. Each within-class suffix count is the maximum of the next boundary count and the current boundary count less the omitted prefix length. Thus this single feasible sign minimizes every individual-axis suffix count. Summation by parts gives the worst score against any nonnegative ordered probe. The net signed sum reaches a suffix maximum at some class boundary, since within a class the signs are positive before they are negative. A single jump at a maximizing boundary attains the optimal parity-grid score and yields the exact timing inequality.

The greedy test is exact for the existence of a common vector. A failed test leaves the general outer maximum to be determined by other bounds. The prefix-count order of complete simple games is related by reversing the class order [Kurz and Tautenhahn, Section 2](https://arxiv.org/html/1001.3045#S2). The fill formula uses the additional parity-grid and original timing correspondence.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/CommonSuffixFill.common_suffix_fill`
- Dependency: [D5/S3/Combinatorics/Polycubes/MultiGapFill](MultiGapFill.md)
