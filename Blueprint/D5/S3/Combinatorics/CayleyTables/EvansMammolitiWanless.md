# Evans–Mammoliti–Wanless Conjecture 4.1

## Abstract

A finite dense rectangle extends to a Latin subsquare of the same group table on its original symbols.

**Definition 1.1 (Latin subsquare slices).**

$$\forall G \in Type,\; [\operatorname{Group}\left(G\right)] [\operatorname{DecidableEq}\left(G\right)] (\forall R \in \operatorname{Finset}\left(G\right),\; \forall C \in \operatorname{Finset}\left(G\right),\; \forall S \in \operatorname{Finset}\left(G\right),\; \operatorname{IsCayleySubsquare}\left(R, C, S\right) \Leftrightarrow ((\forall r \in G,\; (r \in R) \Rightarrow (\{r\} \cdot C = S)) \land (\forall c \in G,\; (c \in C) \Rightarrow (R \cdot \{c\} = S))))$$

*Formalization.* `D5/S3/Combinatorics/CayleyTables/EvansMammolitiWanless.IsCayleySubsquare` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Anthony B. Evans, Adam Mammoliti and Ian M. Wanless (2021). *Latin squares with maximal partial transversals of many lengths*. DOI: [10.1016/j.jcta.2021.105403](https://doi.org/10.1016/j.jcta.2021.105403). URL: <https://arxiv.org/abs/1911.05912v2>.

*Commentary.*

The row at r has entries rc for c in C, and the column at c has entries rc for r in R. The slice equalities give existence for each symbol in each slice. Left and right cancellation give uniqueness. Thus the witness uses the original cells and exactly the original symbol set.

**Theorem 1.2 (Extension at both strict thresholds).**

$$\forall G \in Type,\; [\operatorname{Group}\left(G\right)] [\operatorname{DecidableEq}\left(G\right)] (\forall X \in \operatorname{Finset}\left(G\right),\; \forall Y \in \operatorname{Finset}\left(G\right),\; (|X \cdot Y| < 2 \cdot |X|) \Rightarrow ((2 \cdot |X \cdot Y| < 3 \cdot |Y|) \Rightarrow (\exists R \in \operatorname{Finset}\left(G\right),\; \exists C \in \operatorname{Finset}\left(G\right),\; (X \subseteq R) \land ((Y \subseteq C) \land ((|R| = |X \cdot Y|) \land ((|C| = |X \cdot Y|) \land (\operatorname{IsCayleySubsquare}\left(R, C, X \cdot Y\right))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/CayleyTables/EvansMammolitiWanless.conjecture_4_1` (`✓ std3`). ∎

*Resolves.* `Problems/evans-mammoliti-wanless-2021-cayley-subsquares` (proved) by `D5/S3/Combinatorics/CayleyTables/EvansMammolitiWanless.conjecture_4_1`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"evans-mammoliti-wanless-2021-cayley-subsquares","declaration_gid":"D5/S3/Combinatorics/CayleyTables/EvansMammolitiWanless.conjecture_4_1","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Anthony B. Evans, Adam Mammoliti and Ian M. Wanless (2021). *Latin squares with maximal partial transversals of many lengths*. DOI: [10.1016/j.jcta.2021.105403](https://doi.org/10.1016/j.jcta.2021.105403). URL: <https://arxiv.org/abs/1911.05912v2>.

*Acknowledgement.* Yahya Ould Hamidoune (2008). *Some additive applications of the isoperimetric approach*. DOI: [10.5802/aif.2404](https://doi.org/10.5802/aif.2404). URL: <https://numdam.org/item/AIF_2008__58_6_2007_0/>.

*Commentary.*

Conjecture 4.1, printed page 9. “Let L be a Cayley table of a group G. Suppose that R is an αm × βm submatrix of L containing m symbols, where α > ½ and β > ⅔. Then R is contained in an m × m subsquare of L.”

The cardinality of the pointwise product XY counts distinct symbols. The strict inequalities force both finite index sets and their product to be nonempty. Group G may be infinite.

Row and column intersections identify the two difference sets. The majority-overlap argument, as in Tao’s self-product case, turns their common carrier into a finite subgroup. Counting the fibers of the difference map shows that the column set is more than half the size of that subgroup.

After normalization into the subgroup, a missing symbol gives a complementary product disjoint from the normalized columns. In an occupied coset, the finite generating-set expansion bound would contradict the size bound on this complementary product unless the coset were full. The full cosets give a divisibility contradiction. The expansion proof uses the minimization underlying Hamidoune’s Corollary 6.3, which credits Olson.

Undoing normalization gives row and column cosets. Each row and column runs through the symbol coset by multiplication in the subgroup. With both thresholds strict the conclusion also includes a one-cell rectangle. In the additive group of integers, the source’s equality examples specialize to row and column pairs {0}, {0,1} and {0,1}, {-1,0}, with two and three symbols respectively.

## References

- Truth anchor: `D5/S3/Combinatorics/CayleyTables/EvansMammolitiWanless.IsCayleySubsquare`
- Truth anchor: `D5/S3/Combinatorics/CayleyTables/EvansMammolitiWanless.conjecture_4_1`
