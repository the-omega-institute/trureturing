# A gap in the factorization lengths of a normalized ideal

## Abstract

Factorization lengths of a normalized numerical semigroup ideal can omit an interior length.

**Definition 1.1 (Normalized ideals).**

$$\forall S \in \operatorname{AddSubmonoid}\left(\mathbb{N}\right),\; \forall I \in \operatorname{Set}\left(\mathbb{N}\right),\; (\operatorname{Normalized}\left(S, I\right)) \Leftrightarrow ((0 \in I) \land (I + S = I))$$

*Formalization.* `D5/S3/Arith/NumericalSemigroups/CasabellaIdealLengthIntervalRefutation.Normalized` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Section 3 of Casabella, D’Anna and García-Sánchez, arXiv:2302.09647v2, identifies normalized ideals with subsets of the natural numbers containing zero and fixed by addition of S. All sums of sets below are Minkowski sums, and S denotes the carrier when used as a set.

**Definition 1.2 (Irreducible normalized ideals).**

$$\forall S \in \operatorname{AddSubmonoid}\left(\mathbb{N}\right),\; \forall I \in \operatorname{Set}\left(\mathbb{N}\right),\; (\operatorname{IsIrreducible}\left(S, I\right)) \Leftrightarrow ((\operatorname{Normalized}\left(S, I\right)) \land ((I \ne S) \land (\forall J \in \operatorname{Set}\left(\mathbb{N}\right),\; \forall K \in \operatorname{Set}\left(\mathbb{N}\right),\; (\operatorname{Normalized}\left(S, J\right)) \Rightarrow ((\operatorname{Normalized}\left(S, K\right)) \Rightarrow ((J \ne S) \Rightarrow ((K \ne S) \Rightarrow ((J \ne I) \Rightarrow ((K \ne I) \Rightarrow (J + K \ne I)))))))))$$

*Formalization.* `D5/S3/Arith/NumericalSemigroups/CasabellaIdealLengthIntervalRefutation.IsIrreducible` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Lemma 5.4 excludes a decomposition into two normalized ideals when each differs from both the unit S and the target I.

**Definition 1.3 (Lengths of factorizations).**

$$\forall S \in \operatorname{AddSubmonoid}\left(\mathbb{N}\right),\; \forall I \in \operatorname{Set}\left(\mathbb{N}\right),\; \forall n \in \mathbb{N},\; (n \in \operatorname{lengths}\left(S, I\right)) \Leftrightarrow (\exists L \in \operatorname{List}\left(\operatorname{Set}\left(\mathbb{N}\right)\right),\; (\operatorname{length}\left(L\right) = n) \land ((\operatorname{foldSum}\left(L, S\right) = I) \land (\forall J \in \operatorname{Set}\left(\mathbb{N}\right),\; (J \in L) \Rightarrow (\operatorname{IsIrreducible}\left(S, J\right)))))$$

*Formalization.* `D5/S3/Arith/NumericalSemigroups/CasabellaIdealLengthIntervalRefutation.lengths` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

As in Section 5, a factorization is a finite sum of irreducible normalized ideals. The list may repeat an ideal. The fold starts at S, the unit, and adds the list entries.

**Definition 1.4 (The interval clause of Question 6.4).**

$$(\operatorname{claim}) \Leftrightarrow (\forall S \in \operatorname{AddSubmonoid}\left(\mathbb{N}\right),\; (\operatorname{Finite}\left(\operatorname{complement}\left(S\right)\right)) \Rightarrow (\forall I \in \operatorname{Set}\left(\mathbb{N}\right),\; (\operatorname{Normalized}\left(S, I\right)) \Rightarrow (\forall a \in \mathbb{N},\; \forall b \in \mathbb{N},\; \forall c \in \mathbb{N},\; (a \in \operatorname{lengths}\left(S, I\right)) \Rightarrow ((c \in \operatorname{lengths}\left(S, I\right)) \Rightarrow ((a \le b) \Rightarrow ((b \le c) \Rightarrow (b \in \operatorname{lengths}\left(S, I\right))))))))$$

*Formalization.* `D5/S3/Arith/NumericalSemigroups/CasabellaIdealLengthIntervalRefutation.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Question 6.4 asks whether the set of lengths of a fixed normalized ideal is an interval. Cofiniteness is finiteness of the complement of the additive submonoid in the natural numbers.

**Theorem 1.5 (The interval clause is false).**

$$\neg \operatorname{claim}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/CasabellaIdealLengthIntervalRefutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take S equal to zero together with all natural numbers from 71 onward. Complete the support {0,1,3,4,9,10,12,13,22,23,25,26,31,32,34,35} with the same tail. The resulting ideal has irreducible factorizations of lengths two and four. Taking prefixes below 71 reflects all factorizations of this ideal. The length set is exactly {2,4}. The finite support is the (1,3,9,22) instance of Fan and Tringali, Proposition 4.10 (doi:10.1016/j.jalgebra.2018.07.010). Literature priority for the ideal-length counterexample remains unverified, including the full 2026 manuscript by Zhang.

## References

- Truth anchor: `D5/S3/Arith/NumericalSemigroups/CasabellaIdealLengthIntervalRefutation.IsIrreducible`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/CasabellaIdealLengthIntervalRefutation.Normalized`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/CasabellaIdealLengthIntervalRefutation.claim`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/CasabellaIdealLengthIntervalRefutation.lengths`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/CasabellaIdealLengthIntervalRefutation.result`
