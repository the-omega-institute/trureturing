# Cantorval differences with gaps accumulating at zero

## Abstract

A normalized two-term multigeometric series refutes Marchwicki's Question 5.1.

Jacek Marchwicki asks in Question 5.1 of arXiv:2612.25562v1 whether eventual strict inequality between the running minimum gap and the tail forces zero into the interior of a central Cantor set's Cantorval difference.

**Definition 1.1 (Marchwicki's implication).**

$$claim \Leftrightarrow \begin{aligned}\forall x: \mathbb{N} \to \mathbb{R}, (\forall n, 0<\operatorname{x}\left(n\right)) \Rightarrow \operatorname{Summable}\left(x\right) \Rightarrow \operatorname{tsum}\left(x\right)=1 \Rightarrow \\(\forall n, \operatorname{tail}\left(x, n\right)<\operatorname{x}\left(n\right)) \Rightarrow \operatorname{let} C := \operatorname{achievement}\left(x\right) \operatorname{in}\\\operatorname{Nonempty}\left(\operatorname{interior}\left(C-C\right)\right) \Rightarrow \neg\operatorname{finiteIntervals}\left(C-C\right) \Rightarrow \\(\exists N, \forall n \geq N, \operatorname{runningGap}\left(x, n\right)<\operatorname{tail}\left(x, n\right)) \Rightarrow 0 \in \operatorname{interior}\left(C-C\right)\end{aligned}$$

*Formalization.* `D5/S3/Topology/Measures/MarchwickiCentreGap.claim` (`✓ std3`).

*Citation.* Jacek Marchwicki (2026). *Sum of two central Cantor sets which is a Cantorval with no interval in the middle*. URL: <https://arxiv.org/abs/2612.25562v1>.

*Commentary.*

All sequence indices start at zero. The tail at n is the sum of terms with index strictly greater than n. The running gap at n is the minimum of the term minus its tail over indices zero through n. The achievement set consists of actual HasSum values for arbitrary subsets of the original indices.

Section 1.3 identifies central Cantor sets with normalized fast-convergent achievement sets. Sections 1.1 and 1.4 give the equivalent Cantorval criterion used here. The difference is a translate of the achievement set of the doubled sequence, so it must have nonempty interior and fail to be a finite union of intervals. The predicate finiteIntervals uses finite families of OrdConnected sets and allows all interval endpoint conventions.

**Theorem 1.2 (Refutation of the implication).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/MarchwickiCentreGap.result` (`✓ std3`). ∎

*Resolves.* `Problems/marchwicki-2026-question-5-1` (refuted) by `D5/S3/Topology/Measures/MarchwickiCentreGap.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"marchwicki-2026-question-5-1","declaration_gid":"D5/S3/Topology/Measures/MarchwickiCentreGap.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Jacek Marchwicki (2026). *Sum of two central Cantor sets which is a Cantorval with no interval in the middle*. URL: <https://arxiv.org/abs/2612.25562v1>.

*Commentary.*

Set q = 1/9. At indices 2n and 2n + 1 the witness terms are (60/13) q^(n+1) and (44/13) q^(n+1). Their sum over all blocks is one. In units of q^(n+1), the two tails are 57/13 and 1, and the two term-minus-tail gaps are 3/13 and 31/13. The gap at 2n bounds the running minimum at both indices and is strictly below either tail.

Independent Boolean choices in each of the two subsums give signed digits 15ε + 11η with ε and η in {−1, 0, 1}. Conversely each signed digit has such a pair of Boolean choices. The summable block regrouping gives C − C = (4/117) K, where K is the set of signed-digit series starting at exponent zero.

The signed-digit series map is continuous by a uniform geometric bound on its terms. Its domain is compact, so K and A = qK are compact. The digits cover every residue modulo nine. Given a point a + z with a in A and z an integer, prefix the digit congruent to z modulo nine to show that q(a + z) again belongs to A plus the integers. This closed set contains all integer grids with denominators 9^n and hence covers the real line. Baire category applied to the closed integer translates yields nonempty interior for A, and scaling transfers it to C − C. This uses Kenyon's residue criterion as presented in Marchwicki's Lemma 2.3.

The two-digit prefix integers avoid 41 through 46. The remaining tail bounds exclude the open interval (173/36, 175/36) from K. If |y| < 3/4 and y belongs to K, the first digit vanishes and 9y belongs to K. Thus every q^n copy of the gap is disjoint from K. The excluded points (29/6) q^(n+1) lie between included points 4q^(n+1) and 4q^n and tend to zero. An interval containing two distinct included points must also contain an excluded point, so finitely many intervals cannot cover the set.

## References

- Truth anchor: `D5/S3/Topology/Measures/MarchwickiCentreGap.claim`
- Truth anchor: `D5/S3/Topology/Measures/MarchwickiCentreGap.result`
