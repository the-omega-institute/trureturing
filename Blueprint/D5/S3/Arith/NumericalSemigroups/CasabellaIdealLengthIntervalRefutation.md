# A gap in the factorization lengths of a normalized ideal

## Abstract

Factorization lengths of a normalized numerical semigroup ideal can omit an interior length.

**Definition 1.1 (Normalized ideals).**

$$\forall S \in \operatorname{AddSubmonoid}\left(\mathbb{N}\right),\; \forall I \in \operatorname{Set}\left(\mathbb{N}\right),\; (\operatorname{Normalized}\left(S, I\right)) \Leftrightarrow ((0 \in I) \land (I + S = I))$$

*Formalization.* `D5/S3/Arith/NumericalSemigroups/CasabellaIdealLengthIntervalRefutation.Normalized` (`✓ std3`).

*Citation.* Laura Casabella, Marco D’Anna, and Pedro A. García-Sánchez (2023). *Apéry Sets and the Ideal Class Monoid of a Numerical Semigroup*. DOI: [10.1007/s00009-023-02550-8](https://doi.org/10.1007/s00009-023-02550-8). URL: <https://arxiv.org/abs/2302.09647v2>.

*Commentary.*

Section 3, page 4, describes normalized ideals as subsets of the natural numbers containing zero and closed under addition of S. Since S contains zero, closure is equivalent to I + S = I. All sums of sets below are Minkowski sums, and S denotes the carrier when used as a set.

**Definition 1.2 (Irreducible normalized ideals).**

$$\forall S \in \operatorname{AddSubmonoid}\left(\mathbb{N}\right),\; \forall I \in \operatorname{Set}\left(\mathbb{N}\right),\; (\operatorname{IsIrreducible}\left(S, I\right)) \Leftrightarrow ((\operatorname{Normalized}\left(S, I\right)) \land ((I \ne S) \land (\forall J \in \operatorname{Set}\left(\mathbb{N}\right),\; \forall K \in \operatorname{Set}\left(\mathbb{N}\right),\; (\operatorname{Normalized}\left(S, J\right)) \Rightarrow ((\operatorname{Normalized}\left(S, K\right)) \Rightarrow ((J \ne S) \Rightarrow ((K \ne S) \Rightarrow ((J \ne I) \Rightarrow ((K \ne I) \Rightarrow (J + K \ne I)))))))))$$

*Formalization.* `D5/S3/Arith/NumericalSemigroups/CasabellaIdealLengthIntervalRefutation.IsIrreducible` (`✓ std3`).

*Citation.* Laura Casabella, Marco D’Anna, and Pedro A. García-Sánchez (2023). *Apéry Sets and the Ideal Class Monoid of a Numerical Semigroup*. DOI: [10.1007/s00009-023-02550-8](https://doi.org/10.1007/s00009-023-02550-8). URL: <https://arxiv.org/abs/2302.09647v2>.

*Commentary.*

Section 5 defines irreducibility for nonunits. Lemma 5.4, page 13, excludes a decomposition into two normalized ideals when each differs from both the unit S and the target I.

**Definition 1.3 (Lengths of factorizations).**

$$\forall S \in \operatorname{AddSubmonoid}\left(\mathbb{N}\right),\; \forall I \in \operatorname{Set}\left(\mathbb{N}\right),\; \forall n \in \mathbb{N},\; (n \in \operatorname{lengths}\left(S, I\right)) \Leftrightarrow (\exists L \in \operatorname{List}\left(\operatorname{Set}\left(\mathbb{N}\right)\right),\; (\operatorname{length}\left(L\right) = n) \land ((\operatorname{foldSum}\left(L, S\right) = I) \land (\forall J \in \operatorname{Set}\left(\mathbb{N}\right),\; (J \in L) \Rightarrow (\operatorname{IsIrreducible}\left(S, J\right)))))$$

*Formalization.* `D5/S3/Arith/NumericalSemigroups/CasabellaIdealLengthIntervalRefutation.lengths` (`✓ std3`).

*Citation.* Laura Casabella, Marco D’Anna, and Pedro A. García-Sánchez (2023). *Apéry Sets and the Ideal Class Monoid of a Numerical Semigroup*. DOI: [10.1007/s00009-023-02550-8](https://doi.org/10.1007/s00009-023-02550-8). URL: <https://arxiv.org/abs/2302.09647v2>.

*Commentary.*

The paragraph after Proposition 5.6, page 14, defines a factorization as a finite sum of irreducible normalized ideals. The list allows repetitions and ranges over all factorizations. The fold starts at S, the unit, and adds the list entries.

**Definition 1.4 (The interval clause of Question 6.4).**

$$(\operatorname{claim}) \Leftrightarrow (\forall S \in \operatorname{AddSubmonoid}\left(\mathbb{N}\right),\; (\operatorname{Finite}\left(\operatorname{complement}\left(S\right)\right)) \Rightarrow (\forall I \in \operatorname{Set}\left(\mathbb{N}\right),\; (\operatorname{Normalized}\left(S, I\right)) \Rightarrow (\forall a \in \mathbb{N},\; \forall b \in \mathbb{N},\; \forall c \in \mathbb{N},\; (a \in \operatorname{lengths}\left(S, I\right)) \Rightarrow ((c \in \operatorname{lengths}\left(S, I\right)) \Rightarrow ((a \le b) \Rightarrow ((b \le c) \Rightarrow (b \in \operatorname{lengths}\left(S, I\right))))))))$$

*Formalization.* `D5/S3/Arith/NumericalSemigroups/CasabellaIdealLengthIntervalRefutation.claim` (`✓ std3`).

*Citation.* Laura Casabella, Marco D’Anna, and Pedro A. García-Sánchez (2023). *Apéry Sets and the Ideal Class Monoid of a Numerical Semigroup*. DOI: [10.1007/s00009-023-02550-8](https://doi.org/10.1007/s00009-023-02550-8). URL: <https://arxiv.org/abs/2302.09647v2>.

*Commentary.*

The last sentence of Question 6.4, page 19, asks whether the set of lengths of a fixed normalized ideal is an interval. Cofiniteness is finiteness of the complement of the additive submonoid in the natural numbers.

**Theorem 1.5 (The interval clause is false).**

$$\neg \operatorname{claim}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/CasabellaIdealLengthIntervalRefutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yushuang Fan and Salvatore Tringali (2018). *Power monoids: A bridge between factorization theory and arithmetic combinatorics*. DOI: [10.1016/j.jalgebra.2018.07.010](https://doi.org/10.1016/j.jalgebra.2018.07.010). URL: <https://arxiv.org/abs/1701.09152v6>.

*Commentary.*

Take S equal to zero together with all natural numbers from 71 onward. Complete the support {0,1,3,4,9,10,12,13,22,23,25,26,31,32,34,35} with the same tail. Every prefix point in a factor lies in the target support because the other factors contain zero. Two such prefix points sum to at most 70. This bound lets the ideal proof reflect arbitrary list factorizations into finite factorizations. The length set is exactly {2,4}. The (1,3,9,22) instance of Proposition 4.10, page 30, supplies the support and its lengths in the reduced power monoid of the natural numbers. The Lean proof verifies those finite lengths and transfers them to the ideal. Literature priority for the ideal-length counterexample remains unverified.

## References

- Truth anchor: `D5/S3/Arith/NumericalSemigroups/CasabellaIdealLengthIntervalRefutation.IsIrreducible`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/CasabellaIdealLengthIntervalRefutation.Normalized`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/CasabellaIdealLengthIntervalRefutation.claim`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/CasabellaIdealLengthIntervalRefutation.lengths`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/CasabellaIdealLengthIntervalRefutation.result`
