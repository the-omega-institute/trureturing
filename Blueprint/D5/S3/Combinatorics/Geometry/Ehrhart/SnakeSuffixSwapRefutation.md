# The unrestricted Ehrhart suffix-swap conjecture

## Abstract

A suffix swap can increase the top Ehrhart coefficient of a generalized snake.

**Definition 1.1 (Conjecture 5.3 in arXiv v2).**

$$\forall w \in \operatorname{SnakeWord},\; \forall i \in \mathbb{N},\; \forall k \in \mathbb{N},\; 1 \le i \Rightarrow \left(i \le \operatorname{length}\left(w\right) + 1 \Rightarrow \left(0 < k \Rightarrow \operatorname{coeff}\left(\operatorname{L}\left(\operatorname{swap}\left(w, i\right)\right), k\right) \le \operatorname{coeff}\left(\operatorname{L}\left(w\right), k\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/SnakeSuffixSwapRefutation.claim` (`✓ std3`).

*Citation.* Eon Lee; Andrés R. Vindas-Meléndez; Zhi Wang (2026). *Generalized snake posets, order polytopes, and lattice-point enumeration*. DOI: [10.1016/j.disc.2026.115072](https://doi.org/10.1016/j.disc.2026.115072). URL: <https://arxiv.org/abs/2411.18695v2>.

*Commentary.*

For every generalized snake word w with n letters after epsilon, every suffix index i from 1 through n+1, and every positive degree k, the coefficient of t to the kth power after applying phi_i is asserted to be at most the corresponding coefficient before the swap. SnakeWord is the type of finite L/R lists with an implicit leading epsilon. Epsilon has index 1 and stays fixed. Each polynomial counts lattice points in dilates of the order polytope (§2.2, p. 5) of the generalized snake poset (Definition 2.2, p. 3).

**Theorem 1.2 (The degree-eight coefficient increases).**

$$\neg (\forall w \in \operatorname{SnakeWord},\; \forall i \in \mathbb{N},\; \forall k \in \mathbb{N},\; 1 \le i \Rightarrow \left(i \le \operatorname{length}\left(w\right) + 1 \Rightarrow \left(0 < k \Rightarrow \operatorname{coeff}\left(\operatorname{L}\left(\operatorname{swap}\left(w, i\right)\right), k\right) \le \operatorname{coeff}\left(\operatorname{L}\left(w\right), k\right)\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/SnakeSuffixSwapRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/lee-vindas-melendez-wang-2026-ehrhart-suffix-swap` (refuted) by `D5/S3/Combinatorics/Geometry/Ehrhart/SnakeSuffixSwapRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"lee-vindas-melendez-wang-2026-ehrhart-suffix-swap","declaration_gid":"D5/S3/Combinatorics/Geometry/Ehrhart/SnakeSuffixSwapRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Eon Lee; Andrés R. Vindas-Meléndez; Zhi Wang (2026). *Generalized snake posets, order polytopes, and lattice-point enumeration*. DOI: [10.1016/j.disc.2026.115072](https://doi.org/10.1016/j.disc.2026.115072). URL: <https://arxiv.org/abs/2411.18695v2>.

*Commentary.*

Use w = epsilon RL and i = 3, so phi_3(w) = epsilon RR. Both posets have eight elements. Their common cover relations are 1 < 0, 2 < 0, 3 < 1, 3 < 2, 5 < 3, 5 < 4, 4 < 2, 7 < 5 and 7 < 6. The remaining cover is 6 < 3 for epsilon RL and 6 < 4 for epsilon RR.

The integer points at dilation t are the weakly order-preserving assignments into the integers from 0 through t. Group them by the set of values used. For k distinct values, each surjective assignment into k ranks contributes a binomial polynomial of degree k with leading coefficient 1/k!. At k = 8 the assignments are linear extensions. The exact counts are 12 and 14, so the coefficient rises from 12/8! = 1/3360 to 14/8! = 1/2880.

These values agree with Example 2.10, which uses epsilon LR for the regular snake. Exchanging labels 1 and 2 identifies epsilon LR with epsilon RL. The cut at index 3 in epsilon RL has different adjacent letters. The equal-adjacent-letter hypothesis of Theorem 4.19 and of von Bell et al.'s volume swap lemma applies to a different range of cuts. The ladder and regular-snake volumes also agree with the extremal volume bounds of von Bell et al.'s Theorem 3.10.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SnakeSuffixSwapRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/SnakeSuffixSwapRefutation.result`
- Dependency: [D5/S3/Combinatorics/Geometry/Ehrhart/LatticePolytopeEhrhart](LatticePolytopeEhrhart.md)
