# Hooshmand's Question 3.32

## Abstract

Stable subindices of unbounded open real sets

**Theorem 1.1 (Every positive cardinal up to aleph zero).**

$$\forall (k : \operatorname{Cardinal}), (1 \le k) \Rightarrow ((k \le \operatorname{aleph}_{0}) \Rightarrow (\exists (A : \operatorname{Set}\left(\mathbb{R}\right)), (\operatorname{IsOpen}\left(A\right)) \land ((\forall (t : \mathbb{R}), \exists (a : \mathbb{R}), (a \in A) \land (t < a)) \land ((\neg (\operatorname{Countable}\left(A\right))) \land ((\exists (l : \mathbb{R}), \exists (u : \mathbb{R}), (l < u) \land (\operatorname{Ioo}\left(l, u\right) \subseteq A)) \land ((\exists (B : \operatorname{Set}\left(\mathbb{R}\right)), \operatorname{rightSubfactor}\left(A, B\right)) \land (\forall (B : \operatorname{Set}\left(\mathbb{R}\right)), (\operatorname{rightSubfactor}\left(A, B\right)) \Rightarrow (\operatorname{Cardinal}.\operatorname{mk}\left(B\right) = k))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Additive/HooshmandQuestion332.result` (`✓ std3`). ∎

*Resolves.* `Problems/hooshmand-2026-question-3-32` (proved) by `D5/S3/Arith/Additive/HooshmandQuestion332.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"hooshmand-2026-question-3-32","declaration_gid":"D5/S3/Arith/Additive/HooshmandQuestion332.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Mohammad Hadi Hooshmand (2026). *Subindices and subfactors of infinite groups and numbers*. DOI: [10.48550/arXiv.2604.08724](https://doi.org/10.48550/arXiv.2604.08724). URL: <https://arxiv.org/abs/2604.08724v1>.

*Commentary.*

The rightSubfactor predicate is used with the multiplicative type tag on the real additive group. It requires injective addition on the product of the two member subtypes and inclusion-maximality of the second subset. Commutativity identifies left and right subfactors. Existence together with the common cardinality k makes the spectrum the singleton {k}, so both its infimum and supremum are k. A nondegenerate open interval has the cardinality of the continuum, which implies the witness is uncountable.

For a positive natural n, exclude the nonzero integers strictly between −n and n from the difference set. Enumerate the rational intervals of positive radius less than one quarter lying in this complement. Each stage places two open intervals of the same radius at the enumerated displacement, above all earlier stages with a gap exceeding n. Within-stage differences avoid the forbidden set by the radius bound, symmetry and the enumerated interval condition. Every allowed difference is obtained by choosing two points in the stage whose rational interval contains it. The difference set is exactly the required complement. Any maximal direct subset is finite, and taking its minimum b puts it inside the direct block b + {0,…,n−1}. Maximality gives equality.

For the countably infinite index, take the union of (4^j, 4^j + 1/4) over natural j. The first interval forces separation by at least one quarter, and the integer floor of four times each point gives an injection into the integers. For each natural m the difference set misses (4^m + 1/4, 3·4^m − 1/4). For a finite direct subset choose m with 4^m larger than the magnitudes of all its points plus one quarter. The point 2·4^m is a strict direct extension, since its difference from every existing point lies in the gap. Every maximal direct subset is therefore infinite and countable. Unions of chains of direct subsets remain direct, so Zorn's lemma gives an actual maximal subset in both constructions.

## References

- Truth anchor: `D5/S3/Arith/Additive/HooshmandQuestion332.result`
- Dependency: [D5/S3/Arith/Additive/HooshmandG1Refutation](HooshmandG1Refutation.md)
