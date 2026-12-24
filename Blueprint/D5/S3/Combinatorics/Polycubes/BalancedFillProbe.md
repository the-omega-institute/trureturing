# Balanced Probes Within Equal Margin Gaps

## Abstract

An optimal ordered probe can keep coordinates on equal-gap axes within one parity step.

**Theorem 1.1 (One-step balance within each margin gap).**

$$\begin{aligned}\forall d \in \mathbb{N}, \forall L, U \in \mathbb{N}^{d}, \forall D, r \in \mathbb{N},\\k \le D \land \operatorname{Nonempty}\left(A\right) \Rightarrow \forall e \in \operatorname{Enum}\left(B\right), \operatorname{GapOrdered}\left(e\right) \Rightarrow\\\exists t: B \to \operatorname{Fin}\left(r+1\right), (\forall i \in B, 0 \le \operatorname{Y}\left(t, i\right)) \land \operatorname{Ordered}\left(t, e\right) \land \operatorname{Balanced}\left(t\right) \land \operatorname{M}\left(t\right) = \operatorname{P}\left(r\right)\\\land (\forall n \in \mathbb{N}, \operatorname{Fill}\left(L, U, r+1, D, n\right) \Leftrightarrow 2(r+1)D+\operatorname{M}\left(t\right) \le 2n+kr)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/BalancedFillProbe.balanced_fill_probe` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix natural margins L and U on d axes, a nearest coarse distance D and radius r. The set B contains the k bilateral axes. The feasible sign family is A. An enumeration e in Enum(B) is a bijection from k ordered positions onto B, and GapOrdered(e) says their absolute margin gaps are nondecreasing. The fine indices t lie from zero through r. The score coordinate Y(t,i) is r minus twice the index when the right margin is at least the left margin. Otherwise it is twice the index minus r.

The predicate Ordered(t,e) says these coordinates are nondecreasing along e. Balanced(t) says their absolute difference is at most two for every pair of axes having the same gap. The minimum dot product M(t) pairs the aligned probe coordinates with the aligned feasible direction signs, and P(r) is its maximum over all fine probes. Fill means that some set of whole source blocks inside the rectangle has nearest coarse distance exactly D and fills the target by tick n at width r plus one.

Begin with an ordered optimal probe and minimize the sum of squared fine indices among the nonnegative, nondecreasing optimal probes in the aligned coordinates. If equal-gap axes differ by more than one fine index, take the last occurrence of the smaller index and the first occurrence of the larger index. All axes between them have the same gap. Move one index from the larger value to the smaller value. The two updated indices stay in order between their neighbors, and the score coordinates move two units within the same parity box.

On axes with equal gaps, exchanging the two aligned direction signs preserves feasibility. When the move decreases an adverse sign's dot product, the exchanged sign at the original probe already gives a score no larger than the new one. Therefore the move cannot decrease the minimum. It strictly decreases the sum of squared indices, so a minimizing optimal probe permits no such move. Substitution of its attained grid score gives the exact tick criterion.

**Definition 1.2 (The equal-coordinate claim).**

$$\begin{aligned}\forall d \in \mathbb{N}, \forall L, U \in \mathbb{N}^{d},\\\forall D, r \in \mathbb{N}, k \le D \land \operatorname{Nonempty}\left(A\right) \Rightarrow\\\exists t: B \to \operatorname{Fin}\left(r+1\right), \operatorname{EqualOnTies}\left(t\right) \land \operatorname{M}\left(t\right) = \operatorname{P}\left(r\right)\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/Polycubes/BalancedFillProbe.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The claim C says that in every rectangle with a feasible direction and D at least the number of bilateral axes, an optimal fine probe can have equal score coordinates on each class of equal absolute margin gaps. EqualOnTies(t) denotes this equality condition on the probe t.

**Theorem 1.3 (Equal entries on tied axes can miss the optimal score).**

$$\neg C$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/BalancedFillProbe.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take four bilateral axes with left margins one, right margins two, two, three, three, and nearest distance eight. At radius two the probe with score coordinates zero, two, two, two attains minimum score two. If the first two coordinates are equal, their sum is a multiple of four. The feasible sign with both heavier axes positive and both lighter axes negative gives the upper bound four minus this sum. The two feasible signs with the first two axes and exactly one of the heavier axes positive have average score equal to the sum itself. Thus every probe with an equal first pair has score at most zero, disproving C. The exact timing criterion with unrestricted score two gives the least full-coverage tick twenty-one at width three.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/BalancedFillProbe.balanced_fill_probe`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/BalancedFillProbe.claim`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/BalancedFillProbe.result`
- Dependency: [D5/S3/Combinatorics/Polycubes/OrderedFillProbe](OrderedFillProbe.md)
