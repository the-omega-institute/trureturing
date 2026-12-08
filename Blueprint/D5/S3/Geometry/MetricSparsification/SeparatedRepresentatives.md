# Strictly separated representatives of disjoint finite lists

## Abstract

Strictly separated representatives of disjoint finite lists

The finite selection argument is Lemma 2.8 of the cited source, in the stronger form valid for every real R. Fix an arbitrary metric space X, a real R and a natural N at least one. Every closed R-ball is finite and has at most N points. For any finite index type I and pairwise disjoint finite lists L(i) of at least 4N actual points, one can select a point from each list so that all distances between distinct selected indices are strictly greater than R. No global finiteness or countability assumption on X is made.

**Theorem 1.1 (Simultaneous separated selection).**

$$\forall X \in Type,\; [\operatorname{MetricSpace}\left(X\right)] \forall I \in Type,\; [\operatorname{Finite}\left(I\right)] \forall R \in Real,\; \forall N \in Nat,\; \forall L \in \operatorname{Function}\left(I, \operatorname{Finset}\left(X\right)\right),\; ((1 \le N) \land ((\forall x \in X,\; (\operatorname{FiniteSet}\left(\operatorname{B}\left(x, R\right)\right)) \land (\operatorname{ncard}\left(\operatorname{B}\left(x, R\right)\right) \le N)) \land ((\forall i \in I,\; \forall j \in I,\; (\operatorname{Ne}\left(i, j\right)) \implies (\operatorname{Disjoint}\left(L(i), L(j)\right))) \land (\forall i \in I,\; 4 \cdot N \le \operatorname{card}\left(L(i)\right))))) \implies (\exists y \in \operatorname{Function}\left(I, X\right),\; (\forall i \in I,\; \operatorname{Mem}\left(y(i), L(i)\right)) \land (\forall i \in I,\; \forall j \in I,\; (\operatorname{Ne}\left(i, j\right)) \implies (R < \operatorname{dist}\left(y(i), y(j)\right))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/MetricSparsification/SeparatedRepresentatives.exists_separated_representatives` (`✓ std3`). ∎

*Citation.* Liang Guo, Kang Li, Jiawen Zhang, Jingming Zhu (2026). *Nuclear dimension of uniform Roe algebras, arXiv:2611.18311v1*. URL: <https://arxiv.org/html/2611.18311v1>.

*Commentary.*

In the formula, B(x,R) is the actual closed metric ball, FiniteSet means set finiteness, ncard is set natural cardinality, and card is finite-list cardinality. The function type I to Finset(X) specifies the lists. Pairwise disjointness means Disjoint(L(i),L(j)) for every i distinct from j. All displayed metric distances use the supplied MetricSpace instance.

For a finite set s of indices, let a(s) count all separated partial choices on s. For a fixed point y in a new list, a bad partial choice has a coordinate i whose chosen point z lies in the closed R-ball about y. Disjointness makes the map (i,z) to z injective, so at most N such conflicting coordinate-point pairs exist. Fixing a coordinate value and deleting that coordinate injects its fiber into the partial choices on s minus that coordinate.

Strong induction proves 2N a(s) at most a(s union {l}) whenever l is outside s. The smaller-set inequalities bound every conflicting fiber after multiplication by 2N; summing over at most N pairs bounds twice the number of bad partial choices by a(s). Counting pairs of a partial choice and a point in L(l), then separating good and bad pairs, gives card(L(l)) a(s) at most twice a(s union {l}). The hypothesis card(L(l)) at least 4N yields the induction inequality. The empty partial choice has count one, so all finite partial-choice counts are positive. A choice on all indices gives the required points.

The theorem includes every real R, empty index types and empty ambient spaces whenever the hypotheses hold, and R=0. For negative R the closed balls are empty and strict separation follows from nonnegative distances; the same counting proof applies uniformly. Restricting to nonnegative R recovers the source's range without a separate corollary. The proof uses finite I to enumerate partial choices, positive N and the list sizes to ensure positive extension counts, ball finiteness and its cardinal bound to count conflicts, and disjointness to count each conflicting point only once. Dropping disjointness can prevent selection: five identical lists containing four points have no distinct representatives, even at R=0 with singleton balls. This boundary example is checked separately from the theorem. The constant 4N is the elementary source bound. The sharper Haxell bound mentioned in Remark 2.9 is outside this statement.

This is a formalization of a known finite argument. The source uses the selection result in the construction leading to Proposition 2.7; no nuclear-dimension or Property A assertion is concluded here.

## References

- Truth anchor: `D5/S3/Geometry/MetricSparsification/SeparatedRepresentatives.exists_separated_representatives`
