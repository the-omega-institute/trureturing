# Polynomial bounds for Nathanson's double-sumset realizations

## Abstract

Every admissible ordinary and restricted double-sumset size has a realization in [0, 32k⁴].

**Theorem 1.1 (Ordinary and restricted double-sumset realizations).**

$$(\forall (k : \mathbb{N}), \forall (t : \mathbb{N}), (1 \le k) \Rightarrow ((\operatorname{Nat}.\operatorname{sub}\left(\operatorname{Nat}.\operatorname{mul}\left(2, k\right), 1\right) \le t) \Rightarrow ((t \le \operatorname{Nat}.\operatorname{choose}\left(k + 1, 2\right)) \Rightarrow (\exists (A : \operatorname{Finset}\left(\mathbb{N}\right)), (\operatorname{Finset}.\operatorname{card}\left(A\right) = k) \land ((A \subseteq \operatorname{Finset}.\operatorname{Icc}\left(0, \operatorname{Nat}.\operatorname{mul}\left(32, \operatorname{Nat}.\operatorname{pow}\left(k, 4\right)\right)\right)) \land (\operatorname{Finset}.\operatorname{card}\left(A + A\right) = t)))))) \land (\forall (k : \mathbb{N}), \forall (t : \mathbb{N}), (2 \le k) \Rightarrow ((\operatorname{Nat}.\operatorname{sub}\left(\operatorname{Nat}.\operatorname{mul}\left(2, k\right), 3\right) \le t) \Rightarrow ((t \le \operatorname{Nat}.\operatorname{choose}\left(k, 2\right)) \Rightarrow (\exists (A : \operatorname{Finset}\left(\mathbb{N}\right)), (\operatorname{Finset}.\operatorname{card}\left(A\right) = k) \land ((A \subseteq \operatorname{Finset}.\operatorname{Icc}\left(0, \operatorname{Nat}.\operatorname{mul}\left(32, \operatorname{Nat}.\operatorname{pow}\left(k, 4\right)\right)\right)) \land (\operatorname{Finset}.\operatorname{card}\left(\operatorname{NathansonP7}.\operatorname{restrictedDoubleSums}\left(A\right)\right) = t))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Additive/NathansonDoubleSumsetPolynomialBound.result` (`✓ std3`). ∎

*Resolves.* `Problems/nathanson-double-sumset-polynomial-bound` (proved) by `D5/S3/Arith/Additive/NathansonDoubleSumsetPolynomialBound.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"nathanson-double-sumset-polynomial-bound","declaration_gid":"D5/S3/Arith/Additive/NathansonDoubleSumsetPolynomialBound.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Melvyn B. Nathanson (2025). *Problems in additive number theory. VI: Sizes of sumsets of finite sets*. DOI: [10.1007/s10474-025-01559-7](https://doi.org/10.1007/s10474-025-01559-7). URL: <https://arxiv.org/abs/2411.02365v5>.

*Commentary.*

Problem 1 of arXiv:2603.15556v4, §4, p. 4 restates the coordinate-bound questions in Problems 6 and 7 of arXiv:2411.02365v5, §4, p. 11. Read the restricted equality in both versions as a cardinality equality. Ordinary sums allow repeated summands. Restricted sums require distinct elements of the same finite set.

The proof constructs explicit witnesses by choosing an interval and one extra point with the required deficit from the number of unordered summand pairs. The initial sets for ordinary k = 1 and restricted k = 2 are {0} and {0, 1}. The padding occupies separated ranges for sums of two base elements, mixed sums, and sums of two padding elements. Each new admissible unordered pair contributes a fresh sum, preserving the deficit within the quartic coordinate bound.

The Lean statement certifies the witness sizes, coordinate bound, and exact sumset counts. With binary input length L, the construction gives an O(L)-bit descriptor in O(L³) bit operations. Emitting the sorted explicit list costs O(L³ + kL) bit operations and requires Ω(kL) output bits. These bit-complexity bounds are established by the algorithm analysis.

## References

- Truth anchor: `D5/S3/Arith/Additive/NathansonDoubleSumsetPolynomialBound.result`
