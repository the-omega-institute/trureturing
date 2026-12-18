# Two achievable Cantorvals cover an interval

## Abstract

Two distinct achievable Cantorvals have union equal to the closed interval from 0 to 9/5.

Głąb and Prus-Wiśniowski ask in Problem 20 whether two achievable Cantorvals can have an interval as their union.

**Theorem 1.1 (An explicit pair for Problem 20).**

$$\begin{aligned}(\forall n, 0<\operatorname{x}\left(n\right)) \land (\forall n, 0<\operatorname{y}\left(n\right)) \land \operatorname{HasSum}\left(x, \frac{9}{5}\right) \land \operatorname{HasSum}\left(y, \frac{9}{5}\right) \land\\\operatorname{IsCantorval}\left(E\right) \land \operatorname{IsCantorval}\left(F\right) \land\\E \neq F \land E \cup F = \operatorname{Icc}\left(0, \frac{9}{5}\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/GlabCantorvalUnion.result` (`✓ std3`). ∎

*Resolves.* `Problems/glab-2025-cantorval-union` (proved) by `D5/S3/Topology/Measures/GlabCantorvalUnion.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"glab-2025-cantorval-union","declaration_gid":"D5/S3/Topology/Measures/GlabCantorvalUnion.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Szymon Głąb and Franciszek Prus-Wiśniowski (2025). *Achievement sets — current results and open problems*. URL: <https://arxiv.org/abs/2512.17285v1>.

*Commentary.*

The first sequence x consists of blocks (4, 3, 2) multiplied by successive positive powers of q = 1/6. The second sequence y starts with 6/5 and continues with x scaled by r = 1/3. The sets E and F are respectively subsums(x) and subsums(y). Each point in a subsum set is a HasSum value on a subset of the original natural-number indices. Both positive series have total T = 9/5.

A block gives one of the digits 0, 2, 3, 4, 5, 6, 7, 9. Adding two to each ordinary base-six digit gives the interval I = [2/5, 7/5] inside E. Choosing whether to take the head of y gives F as the union of rE and 6/5 + rE. The hulls of these copies are [0, 3/5] and [6/5, 9/5]. Thus 9/10 belongs to E and lies outside F.

Zero prefixes give q^k I in E and r q^k I in F. At each depth the intervals at scales q^(k+1), r q^k, and q^k overlap in that order, giving a band from q^(k+1) times 2/5 to q^k times 7/5. These bands cover all positive points up to 7/5. The empty selection gives zero, and complementing selected indices reflects each set by z ↦ T − z, completing the cover.

Both sets are compact. In E the gap from T q^k to 2 q^k has attained endpoints for each k ≥ 1. A zero prefix of length k gives a value at most the lower endpoint, and any earlier nonzero digit contributes at least the upper endpoint. The interval q^k I lies between this gap and the next smaller one. These gaps and intervals approach zero, and the two flanking gaps confine the connected component containing each such interval.

At any bounded gap's right endpoint, choose a depth with cylinder hulls shorter than the gap. Each hull meeting the endpoint must start there because its left endpoint belongs to the set. The finite union of the remaining hulls is closed and misses the endpoint. In that neighborhood the set therefore agrees with one affine copy of E. Its gaps and nondegenerate components approach the endpoint from the right. Reflection gives the result at the left endpoint. The same argument uses the finite affine cylinders of F, which has a bounded gap between its two copies.

The survey's gaps are all connected components of the complement. For both sets the exterior rays have finite endpoints at the least point 0 and greatest point T. The gaps and flanked intervals of E already approach 0. On (−6/5, 6/5), F agrees with its lower copy rE, so the same pattern approaches 0 in F. Reflection gives the pattern at T in both sets. IsCantorval requires compactness, a bounded gap, and a distinct bounded gap and a full nondegenerate component in every neighborhood of every finite gap endpoint.

## References

- Truth anchor: `D5/S3/Topology/Measures/GlabCantorvalUnion.result`
