# Maximum-Entry Monotonicity in Muniz's List Reversal

## Abstract

Increasing the maximum from eight to nine can make a list reversible.

**Definition 1.1 (Valid lists).**

$$\forall n \in \mathbb{N},\; \forall L \in \operatorname{List}\left(\mathbb{N}\right),\; \operatorname{Valid}\left(n, L\right) \Leftrightarrow \left(\operatorname{Nodup}\left(L\right) \land \left(\forall x \in \mathbb{N},\; x \in L \Rightarrow \left(0 < x \land x \le n\right)\right)\right)$$

*Formalization.* `D5/S0/Rewriting/TalmageListReversalRefutation.Valid` (`✓ std3`).

*Citation.* Alan Talmage (2026). *A Density Bound for Muñiz’s List Reversal*. DOI: [10.48550/arXiv.2611.25115](https://doi.org/10.48550/arXiv.2611.25115). URL: <https://arxiv.org/abs/2611.25115v1>.

*Commentary.*

A list is valid when its entries are distinct and lie between one and the cap.

**Definition 1.2 (Split and adjacent combine).**

$$\forall n \in \mathbb{N},\; \forall L \in \operatorname{List}\left(\mathbb{N}\right), M \in \operatorname{List}\left(\mathbb{N}\right),\; \operatorname{Move}\left(n, L, M\right) \Leftrightarrow \left(\operatorname{Valid}\left(n, L\right) \land \left(\operatorname{Valid}\left(n, M\right) \land \left(\exists P \in \operatorname{List}\left(\mathbb{N}\right), S \in \operatorname{List}\left(\mathbb{N}\right),\; \exists a \in \mathbb{N}, b \in \mathbb{N},\; (L = \operatorname{put}\left(P, [a + b], S\right) \land M = \operatorname{put}\left(P, [a, b], S\right)) \lor (L = \operatorname{put}\left(P, [a, b], S\right) \land M = \operatorname{put}\left(P, [a + b], S\right))\right)\right)\right)$$

*Formalization.* `D5/S0/Rewriting/TalmageListReversalRefutation.Move` (`✓ std3`).

*Citation.* Alan Talmage (2026). *A Density Bound for Muñiz’s List Reversal*. DOI: [10.48550/arXiv.2611.25115](https://doi.org/10.48550/arXiv.2611.25115). URL: <https://arxiv.org/abs/2611.25115v1>.

*Commentary.*

The notation put(P,L,S) concatenates the prefix P, the list L, and the suffix S. A move uses the same prefix and suffix at both ends and requires both lists valid at the same cap. Validity supplies positivity of the two summands and permits either order when the resulting entries are distinct.

**Definition 1.3 (Reversibility at a fixed cap).**

$$\forall n \in \mathbb{N},\; \forall L \in \operatorname{List}\left(\mathbb{N}\right),\; \operatorname{Reversible}\left(n, L\right) \Leftrightarrow \left(\operatorname{Valid}\left(n, L\right) \land \operatorname{Reach}\left(\operatorname{Move}\left(n\right), L, \operatorname{reverse}\left(L\right)\right)\right)$$

*Formalization.* `D5/S0/Rewriting/TalmageListReversalRefutation.Reversible` (`✓ std3`).

*Citation.* Alan Talmage (2026). *A Density Bound for Muñiz’s List Reversal*. DOI: [10.48550/arXiv.2611.25115](https://doi.org/10.48550/arXiv.2611.25115). URL: <https://arxiv.org/abs/2611.25115v1>.

*Commentary.*

Reach denotes finite reflexive-transitive closure. The same cap is used at every edge, and reverse reverses the order of the original list.

**Definition 1.4 (The maximum-entry conjecture).**

$$claim \Leftrightarrow \left(\forall n \in \mathbb{N},\; \forall P \in \operatorname{List}\left(\mathbb{N}\right), S \in \operatorname{List}\left(\mathbb{N}\right),\; 0 < n \Rightarrow \left(\operatorname{Valid}\left(n, \operatorname{put}\left(P, [n], S\right)\right) \Rightarrow \left(\left(\neg \operatorname{Reversible}\left(n, \operatorname{put}\left(P, [n], S\right)\right)\right) \Rightarrow \left(\neg \operatorname{Reversible}\left(n + 1, \operatorname{put}\left(P, [n + 1], S\right)\right)\right)\right)\right)\right)$$

*Formalization.* `D5/S0/Rewriting/TalmageListReversalRefutation.claim` (`✓ std3`).

*Citation.* Alan Talmage (2026). *A Density Bound for Muñiz’s List Reversal*. DOI: [10.48550/arXiv.2611.25115](https://doi.org/10.48550/arXiv.2611.25115). URL: <https://arxiv.org/abs/2611.25115v1>.

*Commentary.*

The positive entry n is present and bounds every entry, so it is the exact original maximum. Distinctness makes that occurrence unique. Replacing it by n+1 leaves both contexts in place and sets the new cap to n+1.

**Theorem 1.5 (The conjecture is false).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TalmageListReversalRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/talmage-2026-list-reversal-maximum-monotonicity` (refuted) by `D5/S0/Rewriting/TalmageListReversalRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"talmage-2026-list-reversal-maximum-monotonicity","declaration_gid":"D5/S0/Rewriting/TalmageListReversalRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Alan Talmage (2026). *A Density Bound for Muñiz’s List Reversal*. DOI: [10.48550/arXiv.2611.25115](https://doi.org/10.48550/arXiv.2611.25115). URL: <https://arxiv.org/abs/2611.25115v1>.

*Commentary.*

At cap 8 the list [1,2,8,3] has no legal first move. Splits either lack two positive summands or introduce a repeated entry. The first adjacent combine repeats 3, and the other two sums exceed 8. The empty path cannot reach the unequal reverse. At cap 9 the successive lists after [1,2,9,3] are [1,2,4,5,3], [1,6,5,3], [7,5,3], [7,5,2,1], [3,4,5,2,1], and [3,9,2,1]. These six legal moves reach the reverse.

## References

- Truth anchor: `D5/S0/Rewriting/TalmageListReversalRefutation.Move`
- Truth anchor: `D5/S0/Rewriting/TalmageListReversalRefutation.Reversible`
- Truth anchor: `D5/S0/Rewriting/TalmageListReversalRefutation.Valid`
- Truth anchor: `D5/S0/Rewriting/TalmageListReversalRefutation.claim`
- Truth anchor: `D5/S0/Rewriting/TalmageListReversalRefutation.result`
