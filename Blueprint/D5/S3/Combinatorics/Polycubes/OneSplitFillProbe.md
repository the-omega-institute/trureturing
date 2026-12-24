# Two Gap Classes Can Require Split Probes

## Abstract

A reachable ten-axis rectangle requires two nonconstant gap classes at its optimal ordered probe.

**Definition 1.1 (The one-split claim).**

$$\begin{aligned}\forall d, k \in \mathbb{N}, \forall L, U \in \mathbb{N}^{d}, \forall D, r \in \mathbb{N},\\\forall e \in \operatorname{Enum}\left(B\right), k \le D \land \operatorname{Nonempty}\left(A\right) \Rightarrow\\\exists t: B \to \operatorname{Fin}\left(r+1\right), \operatorname{Nonnegative}\left(t\right) \land \operatorname{Ordered}\left(t, e\right) \land \operatorname{OneSplit}\left(t\right) \land \operatorname{M}\left(t\right) = \operatorname{P}\left(r\right)\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/Polycubes/OneSplitFillProbe.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In the claim C, for natural left and right margins let B be the k bilateral axes and A the feasible sign family at coarse distance D. The enumeration e ranges over bijections from k ordered positions to B in nondecreasing order of absolute margin gap. The fine index on each axis ranges from zero through r. The aligned coordinate is r minus twice the fine index if the right margin is at least the left margin, and twice the index minus r otherwise. Nonnegative and Ordered require the aligned coordinates to be nonnegative and nondecreasing along e. OneSplit requires any two nonconstant equal-gap pairs to have the same gap. The score M is the minimum dot product of the aligned probe with the aligned feasible direction signs, and P is the maximum over the full fine grid.

**Theorem 1.2 (One split class can miss the optimum).**

$$\neg C$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/OneSplitFillProbe.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use ten bilateral axes, left margins all one and right margins three, three, eleven four times, twelve twice and forty-three twice. The distance is 108 and the radius is 10. A feasible positive set must carry gap weight at least 98. The aligned coordinates zero, two six times, four, ten, ten attain a minimum score of twelve.

Four feasible positive sets certify the upper bounds. Number the axes from zero. The first two sets are {0, 1, 2, 8, 9} and {2, 3, 4, 5, 6, 7, 8}. The other two are {2, 3, 8, 9} and {0, 1, 2, 3, 4, 6, 7, 8}. For a nonnegative ordered probe, halve the even coordinates to get integers from zero through five. The inequalities from these four sets give score at most twelve. Any score above ten forces unequal halved coordinates on axes zero and one and on axes six and seven. Their two margin gaps are distinct. The original ordered-probe result identifies the sorted optimum with the full-grid optimum. The one-split bound applies to all ordered nonnegative probes, which includes the one-split balanced profiles.

The full-grid comparison uses the Lean theorem ordered_fill_probe. The rectangular timing model and its grouped sign-count recurrence are stated in the [published chapter](https://github.com/the-omega-institute/trureturing-books/blob/6d4c25273cdafb6629ab661ff81b67404f69791b/books/quantum-geometry/en/ch38-s48-fractal-isomorphic-hierarchy-and-1to2-spatiotemporal-renormalization.md#thm-ch38-cooperative-fill-gap-count).

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/OneSplitFillProbe.claim`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/OneSplitFillProbe.result`
- Dependency: [D5/S3/Combinatorics/Polycubes/OrderedFillProbe](OrderedFillProbe.md)
