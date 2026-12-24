# Deficits of weights with nonnegative flip values along a code span

## Abstract

For weights c with nonnegative flip values, c(S) + c(T) <= c(empty set) + c(S symmetric difference T). So the deficits c(empty set) - c(S) add up along symmetric differences, and if the deficits of a family sum to less than c(empty set), every symmetric difference of its members has positive weight.

**Theorem 1.1 (The pair inequality).**

$$\forall N \in \mathbb{N}, \forall c:2^{\operatorname{Fin} N} \to \mathbb{R},\ (\forall A \subseteq \operatorname{Fin} N, 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A))) \implies\ \forall S \subseteq \operatorname{Fin} N, \forall T \subseteq \operatorname{Fin} N, c(S) + c(T) \le c(\emptyset) + c((S \setminus T) \cup (T \setminus S))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingDeficit.add_le_empty_add_symmDiff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let c be real weights on the sets of N cells whose flip values mixture_c(1, signFlip(A)), the sums over S of c(S) (-1)^|S cap A|, are all nonnegative. Then the weights of two sets add up to at most the weight of the empty set plus the weight of their symmetric difference (S minus T) union (T minus S). In terms of the deficit c(empty set) - c(S), which is nonnegative by the page on weight bounds, the deficit of the symmetric difference is at most the sum of the two deficits.

By inversion, 2^N times the difference of the two sides is the sum over A of (1 - (-1)^|S cap A|) (1 - (-1)^|T cap A|) times the flip value at A. Each of the first two factors is 0 or 2, so every term is nonnegative. Neither fairness nor nonnegativity of the weights is used.

The flip values are needed; this example is checked by hand and not part of the formal statement. On two cells the weights 1/2 on {0} and on {1} and 0 elsewhere have flip value -1 at {0, 1}, and for S = {0}, T = {1} the inequality would read 1 <= 0.

**Definition 1.2 (The symmetric difference of the members of a family).**

$$\operatorname{symmDiffSum}(G) = \{a \in \operatorname{Fin} N \mid \operatorname{Odd}(\lvert \{S \in G \mid a \in S\} \rvert)\},\quad G \subseteq 2^{\operatorname{Fin} N}$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Products/MarginalReadingDeficit.symmDiffSum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a family G of sets of N cells this is the set of the cells that lie in an odd number of members of G. It is the symmetric difference of all members of G, taken in any order: for the empty family it is the empty set, and adding a new member S to G replaces it by its symmetric difference with S.

**Theorem 1.3 (The empty family).**

$$\forall N \in \mathbb{N}, \operatorname{symmDiffSum}(\emptyset) = \emptyset$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingDeficit.symmDiffSum_empty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

No cell lies in a member of the empty family, so the symmetric difference of its members is the empty set.

**Theorem 1.4 (Adding a member to a family).**

$$\forall N \in \mathbb{N}, \forall G \subseteq 2^{\operatorname{Fin} N}, \forall S \subseteq \operatorname{Fin} N, \ \neg (S \in G) \implies \operatorname{symmDiffSum}(G \cup \{S\}) = (S \setminus \operatorname{symmDiffSum}(G)) \cup (\operatorname{symmDiffSum}(G) \setminus S)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingDeficit.symmDiffSum_insert` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Adding a set S that is not yet a member of G changes, for the cells of S and for no other cell, whether the number of members containing the cell is odd. If S already lies in G, the family does not change and the formula fails for nonempty S.

**Definition 1.5 (The code span of a family of sets of cells).**

$$\operatorname{codeSpan}(F) = \{\operatorname{symmDiffSum}(G) \mid G \subseteq F\},\quad F \subseteq 2^{\operatorname{Fin} N}$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Products/MarginalReadingDeficit.codeSpan` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The code span of a family F consists of the symmetric differences of all subfamilies of F. It contains the empty set, from the empty subfamily, and every member of F. Viewed as supports of words over the field with two elements, it is the linear span of F.

**Theorem 1.6 (The members of the code span).**

$$\forall N \in \mathbb{N}, \forall F \subseteq 2^{\operatorname{Fin} N}, \forall T \subseteq \operatorname{Fin} N, \ T \in \operatorname{codeSpan}(F) \iff \exists G \subseteq F, \operatorname{symmDiffSum}(G) = T$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingDeficit.mem_codeSpan` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is the definition of the code span: a set of cells lies in it exactly when it is the symmetric difference of the members of some subfamily of F.

**Theorem 1.7 (The empty set lies in every code span).**

$$\forall N \in \mathbb{N}, \forall F \subseteq 2^{\operatorname{Fin} N}, \emptyset \in \operatorname{codeSpan}(F)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingDeficit.empty_mem_codeSpan` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The empty subfamily of F has the empty set as symmetric difference. This holds for F empty as well.

**Theorem 1.8 (The code span contains the family).**

$$\forall N \in \mathbb{N}, \forall F \subseteq 2^{\operatorname{Fin} N}, F \subseteq \operatorname{codeSpan}(F)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingDeficit.subset_codeSpan` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A member S of F is the symmetric difference of the subfamily with the single member S.

**Theorem 1.9 (Code spans are closed under symmetric difference).**

$$\forall N \in \mathbb{N}, \forall F \subseteq 2^{\operatorname{Fin} N}, \ (\forall S \in \operatorname{codeSpan}(F), \forall T \in \operatorname{codeSpan}(F), (S \setminus T) \cup (T \setminus S) \in \operatorname{codeSpan}(F))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingDeficit.symmDiff_mem_codeSpan` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The symmetric difference of two members of the code span of F lies in the code span of F. It is enough to treat one member S of F and one member g of the span, say the symmetric difference of a subfamily G: removing S from G if it is there, and adding it otherwise, gives a subfamily with symmetric difference S symmetric difference g. The general case follows by adding the members of a subfamily one at a time. With the empty set in it, the code span is a linear binary code.

**Theorem 1.10 (The code span is the least linear code containing the family).**

$$\forall N \in \mathbb{N}, \forall F, K \subseteq 2^{\operatorname{Fin} N}, \ \emptyset \in K \land (\forall S \in K, \forall T \in K, (S \setminus T) \cup (T \setminus S) \in K) \land F \subseteq K \implies \operatorname{codeSpan}(F) \subseteq K$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingDeficit.codeSpan_subset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every family K that contains the empty set and the members of F and is closed under symmetric difference contains the code span of F, by induction on the subfamily. As the code span is itself such a family, it is the smallest one. The empty set has to be assumed only for F and K both empty: a nonempty K closed under symmetric difference contains it, since the symmetric difference of a set with itself is empty.

**Theorem 1.11 (The deficit of a symmetric difference of a family).**

$$\forall N \in \mathbb{N}, \forall c:2^{\operatorname{Fin} N} \to \mathbb{R},\ (\forall A \subseteq \operatorname{Fin} N, 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A))) \implies\ \forall G \subseteq 2^{\operatorname{Fin} N}, c(\emptyset) - c(\operatorname{symmDiffSum}(G)) \le \sum_{S \in G} (c(\emptyset) - c(S))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingDeficit.empty_sub_symmDiffSum_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If all flip values are nonnegative, the deficit of the symmetric difference of the members of G is at most the sum of their deficits. The pair inequality is applied once for each member added to G; for the empty family both sides are zero.

**Theorem 1.12 (Deficits in the code span are bounded by the total deficit).**

$$\forall N \in \mathbb{N}, \forall c:2^{\operatorname{Fin} N} \to \mathbb{R},\ (\forall A \subseteq \operatorname{Fin} N, 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A))) \implies\ \forall F \subseteq 2^{\operatorname{Fin} N}, \forall T \in \operatorname{codeSpan}(F), c(\emptyset) - c(T) \le \sum_{S \in F} (c(\emptyset) - c(S))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingDeficit.empty_sub_le_of_mem_codeSpan` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If all flip values are nonnegative, every member of the code span of F has deficit at most the sum of the deficits c(empty set) - c(S) of the members S of F. The previous theorem bounds the deficit of the symmetric difference of a subfamily G by the sum over G, and the remaining members of F contribute nonnegative deficits.

**Theorem 1.13 (A small total deficit makes the whole code span positive).**

$$\forall N \in \mathbb{N}, \forall c:2^{\operatorname{Fin} N} \to \mathbb{R},\ (\forall A \subseteq \operatorname{Fin} N, 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A))) \implies\ \forall F \subseteq 2^{\operatorname{Fin} N}, \sum_{S \in F} (c(\emptyset) - c(S)) < c(\emptyset) \implies \forall T \in \operatorname{codeSpan}(F), 0 < c(T)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingDeficit.pos_of_mem_codeSpan` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If all flip values are nonnegative and the deficits of the members of F sum to less than c(empty set), every member of the code span of F has positive weight, because its deficit is less than c(empty set) as well. When every member of F has the weight of the empty set and this weight is positive, the sum is zero and the whole linear code spanned by F has positive weight.

The strict inequality is needed; this example is checked by hand and not part of the formal statement. On two cells the weights 1/2, 1/4, 1/4 and 0 on the empty set, {0}, {1} and {0, 1} have the flip values 1, 1/2, 1/2 and 0. The deficits of {0} and {1} sum to exactly 1/2, the weight of the empty set, and their symmetric difference {0, 1} has weight 0.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingDeficit.add_le_empty_add_symmDiff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingDeficit.codeSpan`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingDeficit.codeSpan_subset`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingDeficit.empty_mem_codeSpan`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingDeficit.empty_sub_le_of_mem_codeSpan`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingDeficit.empty_sub_symmDiffSum_le`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingDeficit.mem_codeSpan`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingDeficit.pos_of_mem_codeSpan`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingDeficit.subset_codeSpan`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingDeficit.symmDiffSum`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingDeficit.symmDiffSum_empty`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingDeficit.symmDiffSum_insert`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingDeficit.symmDiff_mem_codeSpan`
- Dependency: [D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeLaws](MarginalReadingCodeLaws.md)
