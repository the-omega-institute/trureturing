# Log-concavity of ordered pinnacle class sizes

## Abstract

Ordered pinnacle counts are log-concave on positive sizes. Including size zero gives a failure at centre one for the empty word.

**Definition 1.1 (Counting an ordered pinnacle class).**

$$\forall n \in \operatorname {Nat},\; \forall s \in \operatorname {List}\left(\operatorname {Nat}\right),\; \operatorname {pin}\left(n, s\right) = \operatorname {Nat.card}\left(\{p: \operatorname {Equiv.Perm}\left(\operatorname {Fin}\left(n\right)\right) \mid \operatorname {List.map}\left(v: \operatorname {Fin}\left(n\right) \mapsto \operatorname {Fin.val}\left(v\right) + 1, \operatorname {pinnacleWord}\left(p\right)\right) = s\}\right)$$

*Formalization.* `D5/S0/Certificates/Combinatorics/LiangSaganPinnacle/OrderedPinnacleLogConcavity.pin` (`✓ std3`).

*Citation.* J. Liang and B. E. Sagan (2026). *Log-concavity and log-convexity via distributive lattices*. DOI: [10.1007/s11083-026-09735-2](https://doi.org/10.1007/s11083-026-09735-2). URL: <https://arxiv.org/abs/2408.02782v2>.

*Commentary.*

Section 8, printed pages 34–35, fixes a word of positive labels and counts permutations whose pinnacles occur in exactly that order. Each Fin n value v is read as v+1, so a single list of natural labels works at every size. A label exceeding n gives an empty fibre. The ordered word is computed by `D5/S0/Certificates/Combinatorics/LiangSaganPinnacle/Result.pinnacleWord`.

**Definition 1.2 (Question 8.6(b) with sizes starting at zero).**

$$claim = (\forall s \in \operatorname {List}\left(\operatorname {Nat}\right),\; (\operatorname {List.Nodup}\left(s\right)) \Rightarrow ((\forall a \in \operatorname {Nat},\; (a \in s) \Rightarrow (0 < a)) \Rightarrow (\forall n \in \operatorname {Nat},\; (1 \le n) \Rightarrow (\operatorname {pin}\left(n, s\right)^{2} \ge \operatorname {pin}\left(n - 1, s\right) \cdot \operatorname {pin}\left(n + 1, s\right)))))$$

*Formalization.* `D5/S0/Certificates/Combinatorics/LiangSaganPinnacle/OrderedPinnacleLogConcavity.claim` (`✓ std3`).

*Citation.* J. Liang and B. E. Sagan (2026). *Log-concavity and log-convexity via distributive lattices*. DOI: [10.1007/s11083-026-09735-2](https://doi.org/10.1007/s11083-026-09735-2). URL: <https://arxiv.org/abs/2408.02782v2>.

*Commentary.*

Question 8.6(b), printed page 35, asks about the count sequence for a fixed ordered word of distinct positive integers. Section 1, printed page 1, gives the adjacent inequality in equation (1) for sequences beginning at index zero. The claim uses that convention and allows the empty word.

**Theorem 1.3 (The empty word at centre one).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Combinatorics/LiangSaganPinnacle/OrderedPinnacleLogConcavity.result` (`✓ std3`). ∎

*Resolves.* `Problems/liang-sagan-2026-pinnacle-log-concavity` (refuted) by `D5/S0/Certificates/Combinatorics/LiangSaganPinnacle/OrderedPinnacleLogConcavity.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"liang-sagan-2026-pinnacle-log-concavity","declaration_gid":"D5/S0/Certificates/Combinatorics/LiangSaganPinnacle/OrderedPinnacleLogConcavity.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* J. Liang and B. E. Sagan (2026). *Log-concavity and log-convexity via distributive lattices*. DOI: [10.1007/s11083-026-09735-2](https://doi.org/10.1007/s11083-026-09735-2). URL: <https://arxiv.org/abs/2408.02782v2>.

*Commentary.*

Sizes zero, one, and two have no internal positions, so every permutation at those sizes has empty pinnacle word. The counts are 1, 1, and 2. At centre one the inequality requires 2 to be at most 1.

**Theorem 1.4 (Doubling by insertion at the ends).**

$$\forall s \in \operatorname {List}\left(\operatorname {Nat}\right),\; \forall n \in \operatorname {Nat},\; (0 < n) \Rightarrow ((\neg (n + 1 \in s)) \Rightarrow (\operatorname {pin}\left(n + 1, s\right) = 2 \cdot \operatorname {pin}\left(n, s\right)))$$

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Combinatorics/LiangSaganPinnacle/OrderedPinnacleLogConcavity.pin_succ_eq_two_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When n+1 is absent from the word, the maximum of any permutation in the size n+1 fibre must be an endpoint, since an internal maximum would be a pinnacle. Insertion at either end preserves old internal comparisons. The former endpoint next to the inserted maximum has a larger neighbour and cannot be a new pinnacle. Deletion recovers the smaller permutation and the insertion end. Positive n makes the two ends distinct.

**Theorem 1.5 (Log-concavity on sizes starting at one).**

$$\forall s \in \operatorname {List}\left(\operatorname {Nat}\right),\; \forall n \in \operatorname {Nat},\; (2 \le n) \Rightarrow (\operatorname {pin}\left(n, s\right)^{2} \ge \operatorname {pin}\left(n - 1, s\right) \cdot \operatorname {pin}\left(n + 1, s\right))$$

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Combinatorics/LiangSaganPinnacle/OrderedPinnacleLogConcavity.positive_logConcave` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The inequality holds at every centre n≥2 for any list of natural labels. If n or n+1 occurs in the word, the size n−1 fibre is empty. Otherwise the doubling identity applies to both steps from size n−1 to size n+1 and gives equality. The empty word is included.

**Theorem 1.6 (Log-concavity with size zero for nonempty words).**

$$\forall s \in \operatorname {List}\left(\operatorname {Nat}\right),\; (s \ne []) \Rightarrow (\forall n \in \operatorname {Nat},\; (1 \le n) \Rightarrow (\operatorname {pin}\left(n, s\right)^{2} \ge \operatorname {pin}\left(n - 1, s\right) \cdot \operatorname {pin}\left(n + 1, s\right)))$$

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Combinatorics/LiangSaganPinnacle/OrderedPinnacleLogConcavity.nonempty_logConcave` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonempty word has count zero at size zero, so the product at centre one is zero. At every centre n≥2 the positive-size inequality applies.

## References

- Truth anchor: `D5/S0/Certificates/Combinatorics/LiangSaganPinnacle/OrderedPinnacleLogConcavity.claim`
- Truth anchor: `D5/S0/Certificates/Combinatorics/LiangSaganPinnacle/OrderedPinnacleLogConcavity.nonempty_logConcave`
- Truth anchor: `D5/S0/Certificates/Combinatorics/LiangSaganPinnacle/OrderedPinnacleLogConcavity.pin`
- Truth anchor: `D5/S0/Certificates/Combinatorics/LiangSaganPinnacle/OrderedPinnacleLogConcavity.pin_succ_eq_two_mul`
- Truth anchor: `D5/S0/Certificates/Combinatorics/LiangSaganPinnacle/OrderedPinnacleLogConcavity.positive_logConcave`
- Truth anchor: `D5/S0/Certificates/Combinatorics/LiangSaganPinnacle/OrderedPinnacleLogConcavity.result`
- Truth anchor: `D5/S0/Certificates/Combinatorics/LiangSaganPinnacle/Result.pinnacleWord`
- Dependency: [D5/S0/Certificates/Combinatorics/LiangSaganPinnacle/Result](Result.md)
