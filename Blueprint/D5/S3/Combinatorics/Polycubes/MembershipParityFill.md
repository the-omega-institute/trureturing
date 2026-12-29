# Membership Groups on the Rectangular Parity Grid

## Abstract

Feasible-set membership compresses the original rectangular parity grid and bounds its loss relative to the real box.

**Theorem 1.1 (Exact compression of rectangular grid scores).**

$$\begin{aligned}\operatorname{Rectangle}\left(L, R, D, r, e\right) \land \operatorname{Cover}\left(M, F\right) \Rightarrow\\(\forall v, v \le \operatorname{P}\left(r\right) \Leftrightarrow \exists y, \operatorname{Parity}\left(y\right) \land (\forall S, \operatorname{Generator}\left(S, M\right) \Rightarrow v \le \operatorname{Score}\left(S, y\right)))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/MembershipParityFill.compressed_rectangle_scores` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a reachable wall-free whole-block rectangle with natural margins L and R, prescribed nearest distance D at least the number k of bilateral axes, natural radius r, and a bijection numbering those axes. Let F be the positive sets of the aligned feasible signs. Cover(M,F) requires M to be a finite subfamily of F and every set in F to contain an element of M. One choice is the family of all inclusion-minimal feasible sets.

Each occupied pattern W groups axes lying in exactly the same members of M. For a pattern of size n(W), Parity(y) requires y(W) to lie between n(W) times the parity of r and n(W) times r and to have the parity of the lower endpoint. Score(S,y) sums the y(W) with sign plus when S belongs to W and minus otherwise. The integer P(r) is the full-grid maximum of the worst feasible sign score.

An ordered maximizer has nonnegative aligned coordinates, so restricting the sign tests to the covering family preserves its worst score. Summation over each occupied pattern gives the corresponding row coefficients. Every admissible aggregate can be realized independently by distributing its step-two increments within that group. Reflecting the reconstructed coordinates back gives a probe on the original grid.

The same compression transfers the grid optimum between complete nonempty listings of an arbitrary finite cover and a subfamily contained in it, provided every original row contains a retained row. At each integer threshold and natural radius, apply compressed_feasible_scores to the original cover paired with itself and to the original cover paired with the subfamily. Both instances test the original rows on the same nonnegative parity labels, even when the occupied groups differ. GroupedFillTick.groupedBest_correct identifies the two grouped feasibility predicates, and CompactGroupedFillTick.option_eq_of_achieves identifies the optional optima. The score comparison allows repeated rows and does not require a particular order or a realization by rectangle margins.

**Theorem 1.2 (Loss of the real-box relaxation).**

$$\begin{aligned}\operatorname{Rectangle}\left(L, R, D, r, e\right) \land \operatorname{Cover}\left(M, F\right) \Rightarrow\\\exists x, t, \operatorname{Box}\left(x, t\right) \land (\forall y, s, \operatorname{Box}\left(y, s\right) \Rightarrow s \le t)\\\land \operatorname{P}\left(r\right) \le t \le \operatorname{P}\left(r\right)+E\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/MembershipParityFill.rectangle_signed_group_rounding` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Keep the same hypotheses and patterns. Set a pattern positive in every row at its upper endpoint and a pattern negative in every row at its lower endpoint. For the b remaining occupied patterns, allow any real coordinate in the same interval. The condition Box(x,t) requires these intervals and t at most every resulting row score.

Let m be the number of given covering sets. The loss E is the minimum of b and m minus one, with m minus one replaced by one if m equals three. The attained optimum t of Box lies between P(r) and P(r) plus E. Each unanimous endpoint change improves every row weakly, and the simultaneous parity rounding of the remaining coordinates lifts to an actual grid probe. The result includes an empty set of mixed patterns and radii zero and one.

The unit loss for three rows occurs with left margins all one, right margins (2,2,3,3), nearest distance eight and radius three. From zero-based axes, demand four gives three minimal sets {0,1,2}, {0,1,3} and {2,3}. The first two axes form one group of sum s, and the last two give y and z. Their row scores are s+y-z, s+z-y and y+z-s. The minimum is at most s by averaging the first two and at most 6-s by the third. The real optimum of three is attained at (3,3,3). The parity condition makes s even, so the integer optimum is at most two and (2,3,3) attains two. The exact compression statement lifts this latter witness to the original grid.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/MembershipParityFill.compressed_rectangle_scores`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/MembershipParityFill.rectangle_signed_group_rounding`
- Dependency: [D5/S3/Combinatorics/Polycubes/OrderedFillProbe](OrderedFillProbe.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ParityScoreRounding](ParityScoreRounding.md)
