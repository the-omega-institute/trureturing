# Li's fixed-length composition mode

## Abstract

Three positive ordered parts of sum six refute Li's two proposed maximum positions.

**Definition 1.1 (Largest part of a composition).**

$$\forall (total: \mathbb{N}), \forall (composition: \operatorname{Composition}\left(total\right)), \operatorname{D5.S3.Combinatorics.Partitions.LiCompositionModeRefutation.largestPart}\left(composition\right) = \operatorname{List.foldr}\left(\operatorname{max}, 0, \operatorname{Composition.blocks}\left(composition\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Partitions/LiCompositionModeRefutation.largestPart` (`✓ std3`).

*Citation.* Jiyou Li (2020). *Asymptotic Estimate for the Multinomial Coefficients*. URL: <https://cs.uwaterloo.ca/journals/JIS/VOL23/Li/li14.html>.

*Commentary.*

A composition of a natural number is an ordered list of positive parts with that sum. Folding maximum over the list gives its largest part, with zero for the empty list.

**Definition 1.2 (Cardinality at an exact largest part).**

$$\forall (length: \mathbb{N}), \forall (total: \mathbb{N}), \forall (maximum: \mathbb{N}), \operatorname{D5.S3.Combinatorics.Partitions.LiCompositionModeRefutation.count}\left(length, total, maximum\right) = \operatorname{Nat.card}\left(\{(composition: \operatorname{Composition}\left(total\right)) \mid \operatorname{Composition.length}\left(composition\right) = length \land \operatorname{D5.S3.Combinatorics.Partitions.LiCompositionModeRefutation.largestPart}\left(composition\right) = maximum\}\right)$$

*Formalization.* `D5/S3/Combinatorics/Partitions/LiCompositionModeRefutation.count` (`✓ std3`).

*Citation.* Jiyou Li (2020). *Asymptotic Estimate for the Multinomial Coefficients*. URL: <https://cs.uwaterloo.ca/journals/JIS/VOL23/Li/li14.html>.

*Commentary.*

The cardinality fixes the length, total and largest part while retaining the order of the parts.

**Definition 1.3 (The two-position maximum assertion).**

$$(\operatorname{D5.S3.Combinatorics.Partitions.LiCompositionModeRefutation.claim}: \operatorname{Prop}) = \forall (n: \mathbb{N}), \left(2 < n\right) \to \exists (q: \mathbb{N}), 0 < q \land \left(\left(q = \operatorname{Nat.log2}\left(n\right) \lor q = \operatorname{Nat.log2}\left(n\right) + 1\right) \land \forall (r: \mathbb{N}), \left(0 < r\right) \to \left(\operatorname{D5.S3.Combinatorics.Partitions.LiCompositionModeRefutation.count}\left(n, 2 \cdot n, r\right) \le \operatorname{D5.S3.Combinatorics.Partitions.LiCompositionModeRefutation.count}\left(n, 2 \cdot n, q\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Partitions/LiCompositionModeRefutation.claim` (`✓ std3`).

*Citation.* Jiyou Li (2020). *Asymptotic Estimate for the Multinomial Coefficients*. URL: <https://cs.uwaterloo.ca/journals/JIS/VOL23/Li/li14.html>.

*Commentary.*

For every natural n greater than two, the assertion asks for a positive natural q maximizing the count of n-part compositions of 2n among all positive natural candidate maxima. The two allowed indices are the floor of the binary logarithm of n and its successor. This is the explicit c = 1 mode-location clause of Li's Conjecture 4, Journal of Integer Sequences 23 (2020), Article 20.1.3, p. 3, in the range stated in the abstract.

**Theorem 1.4 (The two-position maximum assertion is false).**

$$\neg (\forall (n: \mathbb{N}), \left(2 < n\right) \to \exists (q: \mathbb{N}), 0 < q \land \left(\left(q = \operatorname{Nat.log2}\left(n\right) \lor q = \operatorname{Nat.log2}\left(n\right) + 1\right) \land \forall (r: \mathbb{N}), \left(0 < r\right) \to \left(\operatorname{D5.S3.Combinatorics.Partitions.LiCompositionModeRefutation.count}\left(n, 2 \cdot n, r\right) \le \operatorname{D5.S3.Combinatorics.Partitions.LiCompositionModeRefutation.count}\left(n, 2 \cdot n, q\right)\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/LiCompositionModeRefutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiyou Li (2020). *Asymptotic Estimate for the Multinomial Coefficients*. URL: <https://cs.uwaterloo.ca/journals/JIS/VOL23/Li/li14.html>.

*Acknowledgement.* R. H. Hardin (entry and table), Robert Gerbicz (formula) (2010). *OEIS A180281 — Triangle of exact maximum occupancies for n balls in n boxes*. URL: <https://oeis.org/A180281>.

*Commentary.*

At length zero the bounded count is one at total zero and zero at every other total. For positive length, removing the first part a gives a bijection in each first-part class with tails of one fewer part and total reduced by a, keeping the same bound. Sum over the positive a allowed by both the total and the bound. Subtract consecutive bounded counts to obtain the exact counts at each positive largest part. At n = 3 the floor of the binary logarithm is 1, so the two permitted indices are 1 and 2. Their counts are 0 and 1, while the count at 3 is 6. Taking r = 3 contradicts the maximum inequality in both cases and refutes the mode-location clause for n > 2. Weak unimodality remains a separate question.

R. H. Hardin's 2010 OEIS A180281, with a formula credited to Robert Gerbicz, already tabulates the positive counts. Adding one to each box occupancy takes row n to ordered positive compositions of 2n into n parts and increases the maximum by one. The n = 3 row gives 1, 6 and 3 at largest parts 2, 3 and 4.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/LiCompositionModeRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Partitions/LiCompositionModeRefutation.count`
- Truth anchor: `D5/S3/Combinatorics/Partitions/LiCompositionModeRefutation.largestPart`
- Truth anchor: `D5/S3/Combinatorics/Partitions/LiCompositionModeRefutation.result`
