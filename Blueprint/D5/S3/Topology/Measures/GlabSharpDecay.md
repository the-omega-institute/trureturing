# Sharp exponential decay in Głąb and Prus-Wiśniowski's Problem 13

## Abstract

A positive exponential base guarantees nullity of the achievement self-sum for every qualifying series exactly when the base is at least three.

Problem 13 of arXiv:2512.17285v1 asks whether a smaller number can replace three in the first implication of Theorem 12. That implication concludes that the achievement self-sum is a Cantor set of Lebesgue measure zero. A positive-measure counterexample refutes the joint conclusion.

**Theorem 1.1 (Exact positive decay threshold for nullity).**

$$\begin{aligned}\forall (c: \mathbb{R}), 0 < c \Rightarrow (3 \le c \Leftrightarrow (\\\forall (a: \mathbb{N} \to \mathbb{R}), (\forall (n: \mathbb{N}), 0 < \operatorname{a}\left(n\right)) \Rightarrow \operatorname{HasSum}\left(a, 1\right) \Rightarrow (\forall (n: \mathbb{N}), \operatorname{tail}\left(a, n\right) < \operatorname{a}\left(n\right)) \Rightarrow \\\operatorname{Tendsto}\left((n: \mathbb{N}) \mapsto c^{n} \cdot \operatorname{tail}\left(a, n\right), \operatorname{atTop}\left(\right), \operatorname{nhds}\left(0\right)\right) \Rightarrow \operatorname{volume}\left(\operatorname{minkowski}\left(2, \operatorname{achievement}\left(a\right)\right)\right) = 0))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/GlabSharpDecay.nullity_threshold` (`✓ std3`). ∎

*Resolves.* `Problems/glab-2025-sharp-decay` (proved) by `D5/S3/Topology/Measures/GlabSharpDecay.nullity_threshold`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"glab-2025-sharp-decay","declaration_gid":"D5/S3/Topology/Measures/GlabSharpDecay.nullity_threshold","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Szymon Głąb and Franciszek Prus-Wiśniowski (2025). *Achievement sets — current results and open problems*. URL: <https://arxiv.org/abs/2512.17285v1>.

*Commentary.*

HasSum a 1 asserts convergence with total one. The tail at index n is the sum of a(n+1+j) over natural j. The achievement set contains exactly the HasSum values on arbitrary subsets of the original indices. The twofold indexed Minkowski sum adds two independently chosen values from that set. Tendsto to nhds(0) along atTop means convergence to zero as the natural index tends to infinity.

The two subseries give counts in {0,1,2} at each index. For a prefix of length n+1, let S be the sum of its weighted terms. All extensions of that prefix lie in the interval from S to S + 2 tail(a,n). The 3^(n+1) prefixes therefore cover the actual self-sum by intervals of total length at most 2 · 3^(n+1) · tail(a,n). For c at least three this bound is at most 6 · c^n · tail(a,n), which tends to zero.

Source index k = n+1 uses the same tail. Its product c^k times the tail is c times the zero-based product, so the two limits to zero are equivalent for positive c.

The same sequence a(n) = 2/3^(n+1) works for all real c with 0 < c < 3. Its terms are positive and sum to one. The tail at n is 1/3^(n+1), which is strictly below the term. The product c^n times the tail is (c/3)^n / 3 and tends to zero.

Each ternary count is realized by selecting the term in exactly that many subseries. For this sequence the self-sum consists of twice the values of all ternary fractions. Every value in [0,1] has such an expansion, with the all-two expansion for one. The self-sum is [0,2] and its Lebesgue measure is two.

## References

- Truth anchor: `D5/S3/Topology/Measures/GlabSharpDecay.nullity_threshold`
