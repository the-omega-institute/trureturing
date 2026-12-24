# Common Suffix Minima for Rectangular Fill

## Abstract

Common suffix minima identify an exact ordered probe with one class boundary.

**Theorem 1.1 (Greedy tests and the attained optimum).**

$$\begin{aligned}\exists n, m, g, e, u, \operatorname{Classes}\left(n, m, g, e\right) \land \operatorname{Minima}\left(u\right)\\\land (\forall j \le n, \forall c, \operatorname{u}\left(j\right) \le c \Leftrightarrow \operatorname{Feasible}\left(\operatorname{Top}\left(j, c\right)\right))\\\land \operatorname{Fits}\left(p\right) \land (\operatorname{Common}\left(u\right) \Leftrightarrow \operatorname{Feasible}\left(p\right))\\\land (\operatorname{Feasible}\left(p\right) \Rightarrow \exists a \le n, \operatorname{Largest}\left(a\right) \land \forall r, \operatorname{P}\left(r\right) = \operatorname{V}\left(r, a\right) \land \operatorname{Attains}\left(r, a, \operatorname{V}\left(r, a\right)\right)\\ \land (\forall t, \operatorname{Fill}\left(r, t\right) \Leftrightarrow 2(r+1)D+\operatorname{V}\left(r, a\right) \le 2t+Kr))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/CommonSuffixFill.common_suffix_fill` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix natural left and right margins in the wall-free rectangular whole-source model. The sign family at nearest distance D is nonempty. D is at least the number K of bilateral axes, and a bijection enumerates those axes by nondecreasing absolute margin gaps. There is an ordered partition into n nonempty equal-gap classes of sizes m with strictly increasing gaps g. Write H for twice D less the baseline capacity, with one-sided capacities retained, and T for the required positive gap sum.

Feasible(p) says that each positive count is at most its class size and the weighted sum of the positive counts reaches T. Let u(j) be the attained minimum of the positive suffix count from j onward. Minima(u) states both attainment and the lower bound for every j from zero through n. Top(j,c) takes all earlier axes and up to c of the heaviest suffix axes. The candidate p has entries u(j) minus u(j+1). Fits(p star) gives its class size bounds. Common is the existence of a feasible vector that attains all the u values.

Put S(j) equal to twice u(j) minus the number of axes in its suffix. Largest(a) means that a is a boundary from zero through n maximizing S. At radius r let b be the parity remainder modulo two. The value V(r,a) is b times S(0) plus (r minus b) times S(a). The full-grid score is P(r). Attains(r,a,V) means that an actual fine probe attains V with aligned coordinates b in the classes before a and r in the others. Fill(r,t) is the original fill-by-tick condition at width r plus one.

Each independent suffix minimum can be found by the heaviest-axis test. Among feasible count vectors constrained to at most c selected axes on the given suffix, filling the prefix and taking the heaviest suffix axes maximizes the weight by cumulative-count comparison. In comparing adjacent minima, an attaining vector at either cut bounds the change by the size of the intervening class. Taking differences therefore gives the only possible common vector. It is a witness exactly when its capacity suffices.

For a common vector, put its positive signs at the lowest indices in each class. Each within-class suffix count is the maximum of the next boundary count and the current boundary count less the omitted prefix length. Thus this single feasible sign minimizes every individual-axis suffix count. Summation by parts gives the worst score against any nonnegative ordered probe. The net signed sum reaches a suffix maximum at some class boundary, since within a class the signs are positive before they are negative. A single jump at a maximizing boundary attains the optimal parity-grid score and yields the exact timing inequality.

The greedy test is exact for the existence of a common vector. A failed test leaves the general outer maximum to be determined by other bounds. The prefix-count order of complete simple games is related by reversing the class order [Kurz and Tautenhahn, Section 2](https://arxiv.org/html/1001.3045#S2). The fill formula uses the additional parity-grid and original timing correspondence.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/CommonSuffixFill.common_suffix_fill`
- Dependency: [D5/S3/Combinatorics/Polycubes/MultiGapFill](MultiGapFill.md)
