# Minimal Chained Sum over a Finite Direction Set

## Abstract

Over a finite set of directions closed under the quarter turn, the least chained sum of 2n directions is the least sum of squared sines of the gaps left in a quarter turn by min(2n, N) of its N points.

**Definition 1.1 (Squared sine modulo a half turn).**

$$\forall t \in \mathbb{R}, \operatorname{sinSq}\left([t]\right)=\sin^{2}(t)$$

*Formalization.* `D5/S3/Quantum/Contextuality/ChainedDirectionMinimum.sinSq` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A direction is an angle modulo π, and [t] is the class of the real number t. The square of the sine has period π, so it is a function of the direction.

**Definition 1.2 (Chains of directions).**

$$\operatorname{IsChain}\left(D, n, x\right) \Leftrightarrow (\forall i < 2n, x_{i} \in D) \land x_{2n}=x_{0}+[\pi/2]$$

*Formalization.* `D5/S3/Quantum/Contextuality/ChainedDirectionMinimum.IsChain` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A chain consists of 2n directions of D, repetitions allowed. The entry after the last one is the first direction turned by π/2. Entries with larger index play no role.

**Definition 1.3 (Chained sum).**

$$\operatorname{chainedSum}\left(n, x\right)=\sum_{i=0}^{2n-1}\operatorname{sinSq}\left(x_{i+1}-x_{i}\right)$$

*Formalization.* `D5/S3/Quantum/Contextuality/ChainedDirectionMinimum.chainedSum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a chain the last term is the squared cosine of the angle between the last and the first direction. So this is the chained Bell quantity of n settings on each side: 2n − 1 neighbouring pairs and one closing pair, with x standing for the polarizer angle or for half the Bloch angle of a direction in a plane. If the correlation of two settings is the cosine of their Bloch angle, the chained correlation sum equals 2n minus twice this number.

The chained inequality goes back to P. M. Pearle (1970) and to S. L. Braunstein and C. M. Caves (1990); these two papers were not re-read. Over all quantum observables the correlation sum is at most 2n·cos(π/(2n)) (S. Wehner, Phys. Rev. A 73 (2006) 022110). Wehner's abstract states the correlation inequality and its bound; writing it with squared sines of half angles is done here, and the bound then becomes the lower bound 2n·sin²(π/(4n)). The theorem below gives the optimum when the directions must come from a given finite set.

**Definition 1.4 (Points in a quarter turn).**

$$p \in \operatorname{quarterPoints}\left(D\right) \Leftrightarrow 0 \le p < \pi/2 \land [p] \in D$$

*Formalization.* `D5/S3/Quantum/Contextuality/ChainedDirectionMinimum.quarterPoints` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

When D is closed under the quarter turn, every class of D modulo π/2 has exactly one representative here, so the number N of these points is the number of classes, and D has 2N elements.

**Definition 1.5 (Points in increasing order).**

$$T=\{\operatorname{point}\left(T, i\right) \mid i < \lvert T\rvert\} \land (\forall i, j, i < j < \lvert T\rvert \Rightarrow \operatorname{point}\left(T, i\right) < \operatorname{point}\left(T, j\right))$$

*Formalization.* `D5/S3/Quantum/Contextuality/ChainedDirectionMinimum.point` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The points of a finite set T of real numbers are numbered from zero in increasing order. Indices beyond the last point give the value 0 and are never used.

**Definition 1.6 (Gap sum).**

$$\operatorname{gapSum}\left(T\right)=\sum_{i=0}^{\lvert T\rvert-1}\sin^{2}(s_{i+1}-s_{i}),\quad s_{i}=\operatorname{point}\left(T, i\right) (i < \lvert T\rvert),\quad s_{\lvert T\rvert}=\operatorname{point}\left(T, 0\right)+\pi/2$$

*Formalization.* `D5/S3/Quantum/Contextuality/ChainedDirectionMinimum.gapSum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The last gap runs from the last point to the first point advanced by π/2, so the gaps of a nonempty set add up to π/2. A single point has the one gap π/2 and gap sum 1.

**Definition 1.7 (Gap sums of subsets of a given size).**

$$\operatorname{gapSums}\left(D, k\right)=\{\operatorname{gapSum}\left(T\right) \mid T \subseteq \operatorname{quarterPoints}\left(D\right) \land \lvert T\rvert=k\}$$

*Formalization.* `D5/S3/Quantum/Contextuality/ChainedDirectionMinimum.gapSums` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

These are the values reached by choosing k of the N points in a quarter turn.

**Definition 1.8 (Least gap sum).**

$$\operatorname{leastGapSum}\left(D, k\right)=\operatorname{inf}\left(\operatorname{gapSums}\left(D, k\right)\right)$$

*Formalization.* `D5/S3/Quantum/Contextuality/ChainedDirectionMinimum.leastGapSum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For k at most N the infimum is a minimum; this is the first clause of the theorem.

**Theorem 1.9 (Minimal chained sum).**

$$\begin{aligned}D \neq \emptyset \land (\forall x \in D, x+[\pi/2] \in D) \land N=\lvert \operatorname{quarterPoints}\left(D\right)\rvert \Rightarrow\\(\forall k \le N, \operatorname{IsLeast}\left(\operatorname{gapSums}\left(D, k\right), \operatorname{leastGapSum}\left(D, k\right)\right)) \land\\(\forall n > 0, \operatorname{IsLeast}\left(\{c \mid \exists x, \operatorname{IsChain}\left(D, n, x\right) \land \operatorname{chainedSum}\left(n, x\right)=c\}, \operatorname{leastGapSum}\left(D, \min(2n, N)\right)\right)) \land\\(\forall k, l, 2 \le k < l \le N \Rightarrow \operatorname{leastGapSum}\left(D, l\right) < \operatorname{leastGapSum}\left(D, k\right)) \land\\(\forall n > 0, (\forall x, \operatorname{IsChain}\left(D, n, x\right) \Rightarrow \operatorname{leastGapSum}\left(D, N\right) \le \operatorname{chainedSum}\left(n, x\right)) \land\\((\exists x, \operatorname{IsChain}\left(D, n, x\right) \land \operatorname{chainedSum}\left(n, x\right)=\operatorname{leastGapSum}\left(D, N\right)) \Leftrightarrow N \le 2n))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Contextuality/ChainedDirectionMinimum.minimal_chained_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here N is the number of points of D in a quarter turn. The minimum for n settings on each side is the least gap sum of min(2n, N) points. It drops strictly with each available point from the third one on, and it reaches the gap sum of all N points exactly when 2n ≥ N. One or two points always give gap sum 1, which is why the strict decrease starts at two.

Two nonnegative angles x and y with x + y ≤ π/2 satisfy sin²(x+y) − sin²x − sin²y = 2·sin x·sin y·cos(x+y) ≥ 0, so splitting a step never raises the cost.

Lower bound: let T be the set of points of a quarter turn visited by the chain, up to quarter turns. Repeat T with period π/2 along the real line and let F increase by sin² of the gap from each point to the next. By the inequality above, a step of length at most π/2 from u to v costs at least |F(v) − F(u)|. Choose for every step of the chain a representative of length at most π/2. The lifted chain ends an odd number of quarter turns away from its start, so F changes by at least the gap sum of T along it, whatever backtracking or winding occurs. Since T has at most min(2n, N) points, the bound follows once it is known that more points give a smaller gap sum.

That comparison uses the same function F: the points of a subset form a walk through the larger set. If the subset has at least two points, all its gaps are shorter than π/2, and a gap that contains a new point makes the inequality strict.

Attainment: visit the points of an optimal T in increasing order, stop at the first point advanced by π/2, and stay there for the remaining steps. Closure under the quarter turn is needed here. The directions 0 and ±arctan 2 are not closed under it. A hand computation shows that every chain in them has sum at least 1, while the set closed up under the quarter turn has gap sum 19/25.

No source for the formula over a finite direction set was found in a web search; no priority is claimed. The theorem concerns directions in one plane.

## References

- Truth anchor: `D5/S3/Quantum/Contextuality/ChainedDirectionMinimum.IsChain`
- Truth anchor: `D5/S3/Quantum/Contextuality/ChainedDirectionMinimum.chainedSum`
- Truth anchor: `D5/S3/Quantum/Contextuality/ChainedDirectionMinimum.gapSum`
- Truth anchor: `D5/S3/Quantum/Contextuality/ChainedDirectionMinimum.gapSums`
- Truth anchor: `D5/S3/Quantum/Contextuality/ChainedDirectionMinimum.leastGapSum`
- Truth anchor: `D5/S3/Quantum/Contextuality/ChainedDirectionMinimum.minimal_chained_sum`
- Truth anchor: `D5/S3/Quantum/Contextuality/ChainedDirectionMinimum.point`
- Truth anchor: `D5/S3/Quantum/Contextuality/ChainedDirectionMinimum.quarterPoints`
- Truth anchor: `D5/S3/Quantum/Contextuality/ChainedDirectionMinimum.sinSq`
