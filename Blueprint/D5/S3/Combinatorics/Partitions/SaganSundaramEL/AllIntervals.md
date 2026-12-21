# Sagan–Sundaram's EL-labeling question

## Abstract

Divisible ordered partitions admit strict and weak EL-labelings on every closed interval.

**Theorem 1.1 (EL-labelings of the divisible ordered-partition poset).**

$$\forall d \in \mathbb{N},\; \forall m \in \mathbb{N},\; \exists s \in \operatorname{Labels}\left(d, m\right),\; \exists w \in \operatorname{Labels}\left(d, m\right),\; (\forall a \in \operatorname{Nonbottom}\left(d, m\right),\; \forall h \in \operatorname{BottomCover}\left(a\right),\; (\operatorname{Val}\left(s, \operatorname{BottomEdge}\left(a, h\right)\right) = \operatorname{Inv}\left(a\right)) \land (\operatorname{Val}\left(w, \operatorname{BottomEdge}\left(a, h\right)\right) = \operatorname{Inv}\left(a\right))) \land ((\forall a \in \operatorname{Nonbottom}\left(d, m\right),\; \forall b \in \operatorname{Nonbottom}\left(d, m\right),\; \forall h \in \operatorname{Cover}\left(a, b\right),\; (\operatorname{Val}\left(s, \operatorname{MergeEdge}\left(a, b, h\right)\right) = \operatorname{StrictLabel}\left(m, a, b\right)) \land (\operatorname{Val}\left(w, \operatorname{MergeEdge}\left(a, b, h\right)\right) = \operatorname{WeakLabel}\left(m, a, b\right))) \land (\forall x \in \operatorname{Faces}\left(d, m\right),\; \forall y \in \operatorname{Faces}\left(d, m\right),\; x \le y \Rightarrow (\exists c \in \operatorname{MaxChains}\left(x, y\right),\; (\forall t \in \operatorname{MaxChains}\left(x, y\right),\; \operatorname{Strict}\left(s, t\right) \Leftrightarrow t = c) \land ((\forall t \in \operatorname{MaxChains}\left(x, y\right),\; \operatorname{Weak}\left(w, t\right) \Leftrightarrow t = c) \land (\forall t \in \operatorname{MaxChains}\left(x, y\right),\; t \ne c \Rightarrow ((\operatorname{Lex}\left(s, c, t\right)) \land (\operatorname{Lex}\left(w, c, t\right))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/SaganSundaramEL/AllIntervals.sagan_sundaram_question_2_8` (`✓ std3`). ∎

*Resolves.* `Problems/sagan-sundaram-2026-question-2-8` (proved) by `D5/S3/Combinatorics/Partitions/SaganSundaramEL/AllIntervals.sagan_sundaram_question_2_8`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"sagan-sundaram-2026-question-2-8","declaration_gid":"D5/S3/Combinatorics/Partitions/SaganSundaramEL/AllIntervals.sagan_sundaram_question_2_8","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Bruce E. Sagan; Sheila Sundaram (2026). *Ordered set partition posets*. DOI: [10.48550/arXiv.2506.23355](https://doi.org/10.48550/arXiv.2506.23355). URL: <https://arxiv.org/pdf/2506.23355v3#page=9>.

*Commentary.*

Question 2.8 in Sagan and Sundaram, arXiv:2506.23355v3, §2, asks for an EL-labeling of the ordered d-divisible partition poset. The construction works for all natural d and m on Fin (dm) with the adjoined bottom. When dm = 0 the poset is a singleton.

The two functions label actual cover edges globally by integers from zero through (dm) choose two. Both assign the count of cross-block inversions to a bottom edge. At a merge, write N for (dm) choose two and k for the number of source blocks. A cut is bad if a value in the block on its left exceeds a value in the block on its right. The strict label is m−k+b at a bad cut and N−g at a good cut, where b and g count cuts of the corresponding kind strictly to its right. The weak label subtracts m−k.

Faces and Nonbottom denote the face and nonbottom carriers. Labels is the type of maps from actual covers to Fin ((dm) choose two plus one). The cover arguments h package the corresponding edges. MaxChains denotes chains maximal by inclusion in the specified interval. Strict and Weak test adjacent labels and Lex compares the two ascending words using strict order on natural labels.

In every closed interval there is a single maximal chain that is uniquely strictly rising for the strict labeling and uniquely weakly rising for the weak labeling. Under each labeling its word is strictly lexicographically smaller than the word of every other maximal chain. Words follow the unique ascending cover paths, and an interval with equal endpoints has the empty word.

Above bottom, transfer the native greedy proof to the exact divisible restriction. From bottom, choose the blockwise sorted atom followed by its rising suffix. It has the unique least bottom label. Every other atom has a feasible bad merge, so a rising suffix would start with a label strictly below its bottom-edge label.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/SaganSundaramEL/AllIntervals.sagan_sundaram_question_2_8`
- Dependency: [D5/S3/Combinatorics/Partitions/SaganSundaramEL/BottomAtoms](BottomAtoms.md)
- Dependency: [D5/S3/Combinatorics/Partitions/SaganSundaramEL/NonbottomIntervals](NonbottomIntervals.md)
- Dependency: [D5/S3/Combinatorics/Poset/IntervalCoverPaths](../../Poset/IntervalCoverPaths.md)
