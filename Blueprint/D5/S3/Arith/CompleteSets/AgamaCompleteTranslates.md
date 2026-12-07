# Complete translates of finite integer sets

## Abstract

The complete shifts of {3, 6} are exactly {-9, -6, -5, -4, -3, 0}, and zero works below any positive bound.

Agama’s Question 2 reads, “If the set F is complete, does there exist some integer s < M such that F + {s} is complete?” Both arXiv versions leave M free and give no restriction on its sign. Here addition is pointwise, and completeness means that the sum of the distinct elements divides their product. [ArXiv v1, §5](https://arxiv.org/pdf/1802.05124v1#page=6) · [ArXiv v2, Definition 3.1 and §5](https://arxiv.org/pdf/1802.05124v2#page=6)

**Theorem 1.1 (Sum and difference criterion).**

$$\forall a: \mathbb{Z}, b: \mathbb{Z}, \operatorname{Complete}\left(\left\{a, b\right\}\right) \iff a = b \lor 4 (a + b) \mid (a + b)^{2} - (b - a)^{2}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CompleteSets/AgamaCompleteTranslates.complete_pair_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For distinct entries the product is ab. Four times this product equals (a+b)² − (b−a)². If the entries coincide, the set is a complete singleton.

**Theorem 1.2 (Odd sum).**

$$\forall a: \mathbb{Z}, b: \mathbb{Z}, \operatorname{Odd}\left(a + b\right) \Rightarrow (\operatorname{Complete}\left(\left\{a, b\right\}\right) \iff a + b \mid (b - a)^{2})$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CompleteSets/AgamaCompleteTranslates.complete_pair_iff_of_odd_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An odd sum is coprime to four and the entries are distinct. Removing the factor four and subtracting the square of the sum leaves divisibility by the squared difference.

**Theorem 1.3 (Even sum).**

$$\forall a: \mathbb{Z}, b: \mathbb{Z}, a \neq b \Rightarrow \operatorname{Even}\left(a + b\right) \Rightarrow (\operatorname{Complete}\left(\left\{a, b\right\}\right) \iff a + b \mid (\frac{a + b}{2})^{2} - (\frac{b - a}{2})^{2})$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CompleteSets/AgamaCompleteTranslates.complete_pair_iff_of_even_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the distinct entries have even sum, both halves are integral and their squared difference is ab.

**Theorem 1.4 (Distinct zero-sum pair).**

$$\forall a: \mathbb{Z}, b: \mathbb{Z}, a \neq b \Rightarrow a + b = 0 \Rightarrow \neg \operatorname{Complete}\left(\left\{a, b\right\}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CompleteSets/AgamaCompleteTranslates.not_complete_pair_of_sum_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A distinct zero-sum pair has nonzero product, so its sum cannot divide its product.

**Theorem 1.5 (Exact shifts of the pair {3, 6}).**

$$\forall s: \mathbb{Z}, \operatorname{Complete}\left(\left\{3, 6\right\} + \left\{s\right\}\right) \iff s \in \left\{-9, -6, -5, -4, -3, 0\right\}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CompleteSets/AgamaCompleteTranslates.complete_translate_three_six_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The translated sum is 2s+9 and the difference stays 3. Thus 2s+9 must be a signed divisor of 9. The six signed divisors give exactly the listed shifts.

**Theorem 1.6 (Exact bound for the pair {3, 6}).**

$$\forall M: \mathbb{Z}, (\exists s: \mathbb{Z}, s < M \land \operatorname{Complete}\left(\left\{3, 6\right\} + \left\{s\right\}\right)) \iff -9 < M$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CompleteSets/AgamaCompleteTranslates.exists_complete_translate_three_six_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The least complete shift is −9, and the bound is strict.

**Theorem 1.7 (A prescribed bound can fail).**

$$\operatorname{Complete}\left(\left\{3, 6\right\}\right) \land \neg (\exists s: \mathbb{Z}, s < -9 \land \operatorname{Complete}\left(\left\{3, 6\right\} + \left\{s\right\}\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CompleteSets/AgamaCompleteTranslates.three_six_counterexample_at_neg_nine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The pair {3, 6} is complete, with product 18 and sum 9. If M is an arbitrary prescribed integer, M = −9 gives a counterexample.

**Theorem 1.8 (Every positive bound admits a shift).**

$$\forall F: \operatorname{Finset}\left(\mathbb{Z}\right), M: \mathbb{Z}, \operatorname{Complete}\left(F\right) \Rightarrow 0 < M \Rightarrow (\exists s: \mathbb{Z}, s < M \land \operatorname{Complete}\left(F + \left\{s\right\}\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CompleteSets/AgamaCompleteTranslates.exists_complete_translate_of_pos_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For M > 0 the zero shift preserves F. If M may be chosen, the single choice M = 1 works for every complete F.

For the universal reading over all complete finite integer sets, the condition M > 0 is also necessary. Negation preserves completeness by Agama’s Theorem 3.2(vi) applied with multiplier −1 in both directions. Thus the complete shifts of {−3, −6} are the negatives of the listed shifts, with least shift 0. This rules out M ≤ 0. For a bound depending on F, any element a of F supplies a complete shift s = −a because the translated product is zero. Theorem 3.4 uses this same zero-product argument for the normalized set. [ArXiv v2, Theorems 3.2 and 3.4](https://arxiv.org/pdf/1802.05124v2#page=2)

The journal record gives the publication metadata. Its accessible preview does not establish whether the journal text specifies M. [Journal article](https://doi.org/10.1007/s13226-020-0433-5)

## References

- Truth anchor: `D5/S3/Arith/CompleteSets/AgamaCompleteTranslates.complete_pair_iff`
- Truth anchor: `D5/S3/Arith/CompleteSets/AgamaCompleteTranslates.complete_pair_iff_of_even_sum`
- Truth anchor: `D5/S3/Arith/CompleteSets/AgamaCompleteTranslates.complete_pair_iff_of_odd_sum`
- Truth anchor: `D5/S3/Arith/CompleteSets/AgamaCompleteTranslates.complete_translate_three_six_iff`
- Truth anchor: `D5/S3/Arith/CompleteSets/AgamaCompleteTranslates.exists_complete_translate_of_pos_bound`
- Truth anchor: `D5/S3/Arith/CompleteSets/AgamaCompleteTranslates.exists_complete_translate_three_six_iff`
- Truth anchor: `D5/S3/Arith/CompleteSets/AgamaCompleteTranslates.not_complete_pair_of_sum_zero`
- Truth anchor: `D5/S3/Arith/CompleteSets/AgamaCompleteTranslates.three_six_counterexample_at_neg_nine`
