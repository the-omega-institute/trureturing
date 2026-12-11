# Admissible-overlap probabilities of permutations

## Abstract

A finite recurrence and a limit for prescribed admissible-overlap sets.

**Definition 1.1 (Admissible overlap sizes).**

$$\forall n \in \mathbb{N},\; \forall A \in \operatorname{Perm}\left(\operatorname{Fin}\left(n\right)\right),\; \forall j \in \mathbb{N},\; j \in \operatorname{admissibleOverlaps}\left(A\right) \Leftrightarrow (j \le n \land \operatorname{prefixPattern}\left(A, j\right) = \operatorname{smallestPattern}\left(A, j\right))$$

*Formalization.* `D5/S3/Combinatorics/Permutation/JedinaJelinekAdmissibleOverlaps.admissibleOverlaps` (`✓ std3`).

*Citation.* Karolína Jediná and Vít Jelínek (2026). *Avoiding All Patterns Except One*. DOI: [10.48550/arXiv.2612.14788](https://doi.org/10.48550/arXiv.2612.14788). URL: <https://arxiv.org/html/2612.14788v1#S5.p2.1>.

*Commentary.*

Section 1 compares the patterns of the leftmost and bottommost entries. For j ≤ n, prefixPattern reads the first j positions and smallestPattern reads the positions of the j smallest values. Each reads in increasing position order and replaces the selected values by their ranks in Fin(j). Using zero-based positions and ranks preserves the comparisons in both restrictions.

**Definition 1.2 (Completion weight for a common pattern).**

$$\forall X \in \operatorname{Finset}\left(\mathbb{N}\right),\; \forall n \in \mathbb{N},\; \forall j \in \mathbb{N},\; \operatorname{overlapWeight}\left(X, n, j\right) = \sum_{m \in X \cup \left\{j\right\}} \operatorname{choose}\left(n - j, j - m\right)^{2} \cdot (n - j - \left(j - m\right))!$$

*Formalization.* `D5/S3/Combinatorics/Permutation/JedinaJelinekAdmissibleOverlaps.overlapWeight` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Karolína Jediná and Vít Jelínek (2026). *Avoiding All Patterns Except One*. DOI: [10.48550/arXiv.2612.14788](https://doi.org/10.48550/arXiv.2612.14788). URL: <https://arxiv.org/html/2612.14788v1#S5.p2.1>.

*Commentary.*

The definition uses natural subtraction for all its arguments. In the counting range where every size in X is at most j and j ≤ n, m counts the entries shared by the prefix and smallest-values subsequence. If their common pattern has overlap set X ∪ {j}, its restrictions agree on those entries exactly for m in X ∪ {j}. For each such m there are two choices of j − m elements from a tail of size n − j. One chooses the larger values in the prefix and the other chooses the positions after the prefix for the remaining small values. The common pattern fixes all placements on the two restrictions. The factorial counts the arbitrary bijections between unused positions and values. The binomial coefficient vanishes when j − m exceeds n − j.

**Definition 1.3 (Exact overlap-set count).**

$$\forall X \in \operatorname{Finset}\left(\mathbb{N}\right),\; \forall n \in \mathbb{N},\; \operatorname{overlapCount}\left(X, n\right) = \left|\{ A \in \operatorname{Perm}\left(\operatorname{Fin}\left(n\right)\right) \mid \operatorname{admissibleOverlaps}\left(A\right) = X \cup \left\{n\right\} \}\right|$$

*Formalization.* `D5/S3/Combinatorics/Permutation/JedinaJelinekAdmissibleOverlaps.overlapCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Karolína Jediná and Vít Jelínek (2026). *Avoiding All Patterns Except One*. DOI: [10.48550/arXiv.2612.14788](https://doi.org/10.48550/arXiv.2612.14788). URL: <https://arxiv.org/html/2612.14788v1#S5.p2.1>.

*Commentary.*

The count includes exactly the permutations of Fin(n) whose overlap set equals X ∪ {n}. Dividing by n! gives the corresponding probability under the uniform distribution on all permutations of Fin(n).

**Theorem 1.4 (Finite recurrence and limiting probability).**

$$\forall X \in \operatorname{Finset}\left(\mathbb{N}\right),\; (0 \in X \land 1 \in X) \Rightarrow ((\forall n \in \mathbb{N},\; \max(X) \le n \Rightarrow \operatorname{a}\left(X, n\right) + \sum_{\max(X) < j < n} \operatorname{a}\left(X, j\right) \cdot \operatorname{B}\left(X, n, j\right) = \operatorname{a}\left(X, \max(X)\right) \cdot \operatorname{B}\left(X, n, \max(X)\right)) \land (\lim_{n \to \infty} \frac{\operatorname{a}\left(X, n\right)}{n!} = \frac{\operatorname{a}\left(X, \max(X)\right)}{(\max(X)!)^{2}} - \sum_{\max(X) < j} \frac{\operatorname{a}\left(X, j\right)}{(j!)^{2}}))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/JedinaJelinekAdmissibleOverlaps.result` (`✓ std3`). ∎

*Resolves.* `Problems/jedina-jelinek-2026-admissible-overlap-probabilities` (proved) by `D5/S3/Combinatorics/Permutation/JedinaJelinekAdmissibleOverlaps.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"jedina-jelinek-2026-admissible-overlap-probabilities","declaration_gid":"D5/S3/Combinatorics/Permutation/JedinaJelinekAdmissibleOverlaps.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Karolína Jediná and Vít Jelínek (2026). *Avoiding All Patterns Except One*. DOI: [10.48550/arXiv.2612.14788](https://doi.org/10.48550/arXiv.2612.14788). URL: <https://arxiv.org/html/2612.14788v1#S5.p2.1>.

*Commentary.*

Section 5 asks for the probability of exactly the overlap set {0, 1, n} and its limit, then for the limit with {0, 1} replaced by any fixed finite set X containing 0 and 1. Write a(X,n) for overlapCount X n and B(X,n,j) for overlapWeight X n j. At n = max X the recurrence has an empty sum and weight one. The value a(X,max X) counts overlap set X at that size.

At larger sizes, count permutations with overlap set X through max X. Partition by the first larger overlap j, which exists because n is an overlap. The common size-j pattern inherits exactly the overlaps through j, so its overlap set is X ∪ {j}. Each such pattern contributes B(X,n,j) completions. At j = n the weight is one and the contribution is a(X,n).

After division by n!, the shared size has a hypergeometric distribution from intersecting a fixed prefix of size j with the uniform positions of the j smallest values. Each normalized multiplicity is its mass at m times m! divided by (j!)². The first moment j²/n concentrates the mass at zero for each fixed j. Since 0 belongs to X, the contribution from m in X tends to a(X,j)/(j!)² and is bounded by the summable sequence (max X)!/j!. The sum of the additional m = j terms for max X < j < n is at most 3/n for n ≥ 1. The real limit takes n through the naturals and sums over j > max X, with zero terms at all other natural indices.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/JedinaJelinekAdmissibleOverlaps.admissibleOverlaps`
- Truth anchor: `D5/S3/Combinatorics/Permutation/JedinaJelinekAdmissibleOverlaps.overlapCount`
- Truth anchor: `D5/S3/Combinatorics/Permutation/JedinaJelinekAdmissibleOverlaps.overlapWeight`
- Truth anchor: `D5/S3/Combinatorics/Permutation/JedinaJelinekAdmissibleOverlaps.result`
