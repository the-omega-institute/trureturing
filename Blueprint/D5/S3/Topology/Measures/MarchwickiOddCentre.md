# Odd Minkowski powers with a centre interval

## Abstract

For each odd power at least five, a central Cantor set has a centre interval in that Minkowski power and gaps accumulating at the centre of the next power.

**Definition 1.1 (The first implication in Marchwicki's Question 4.8).**

$$claim \Leftrightarrow \begin{aligned}\forall p: \mathbb{N}, 5 \leq p \Rightarrow \operatorname{Odd}\left(p\right) \Rightarrow \\\forall a: \mathbb{N} \to \mathbb{R}, (\forall n, 0<\operatorname{a}\left(n\right)) \Rightarrow \operatorname{Summable}\left(a\right) \Rightarrow \operatorname{tsum}\left(a\right)=1 \Rightarrow \\(\forall n, \operatorname{tail}\left(a, n\right)<\operatorname{a}\left(n\right)) \Rightarrow \operatorname{let} C := \operatorname{achievement}\left(a\right) \operatorname{in}\\\frac{p}{2} \in \operatorname{interior}\left(\operatorname{minkowski}\left(p, C\right)\right) \Rightarrow \frac{p+1}{2} \in \operatorname{interior}\left(\operatorname{minkowski}\left(p+1, C\right)\right)\end{aligned}$$

*Formalization.* `D5/S3/Topology/Measures/MarchwickiOddCentre.claim` (`✓ std3`).

*Citation.* Jacek Marchwicki (2026). *Sum of two central Cantor sets which is a Cantorval with no interval in the middle*. URL: <https://arxiv.org/abs/2612.25562v1>.

*Commentary.*

Section 1.3 of arXiv:2612.25562v1 identifies central Cantor sets with achievement sets of normalized fast-convergent positive series. The tail at n starts at n + 1. The achievement set uses the sums of subseries on arbitrary subsets of the original indices. The Minkowski power consists of sums of real-valued families indexed by Fin p with all values in C. Its centre is the real number p/2.

**Theorem 1.2 (Refutation of the implication).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/MarchwickiOddCentre.result` (`✓ std3`). ∎

*Resolves.* `Problems/marchwicki-2026-question-4-8-first-implication` (refuted) by `D5/S3/Topology/Measures/MarchwickiOddCentre.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"marchwicki-2026-question-4-8-first-implication","declaration_gid":"D5/S3/Topology/Measures/MarchwickiOddCentre.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Jacek Marchwicki (2026). *Sum of two central Cantor sets which is a Cantorval with no interval in the middle*. URL: <https://arxiv.org/abs/2612.25562v1>.

*Commentary.*

Put b = p + 1 = 2s, N = b³, and q = 1/N. The geometric blocks use weights b²(b − 1), b(b − 1), and b + 1. The weights sum to N + 1. Multiplying the exponent-zero terms by (1 − q)/(N + 1) gives the normalized achievement set D. Each coefficient in an m-fold sum counts the selected copies at that index. Choosing an initial segment of the m copies at each index realizes every coefficient sequence with values from zero to m.

For pD the digits cover every residue modulo N. Choose the coefficient of the last weight first, then the middle and first coefficients using two further divisions by b. The digit series form a compact range by uniform geometric convergence. Prefixing a digit of the required residue shows that the compact range scaled by q plus the integers is closed under multiplication by q. This closed set contains the grids with denominators Nⁿ, so it covers the real line. Baire category and rescaling give interior for pD.

For bD, subtracting s gives signed coefficients between −s and s. The leading nonzero coefficient bounds the absolute value of the digit below by b + 1. A digit below the maximum is also at least b + 1 below it. Twice the tail bound is strictly below b + 1, which leaves a gap below the maximum and forces the first digit of every sufficiently small member to vanish. Prepending zero blocks carries the gap toward the centre at every scale.

Prepending zero blocks places a positive interior point u of pD below 1/2. With λ = 1/(b − 2u), prepend the term 1 − λ to the terms for λD. The resulting series has sum one and preserves strict fast convergence, including at its first term. The branch selecting the first term s times in the p-fold sum maps u to p/2. In the b-fold sum the same branch is the only one meeting a neighbourhood of s because λ(s + 1) < 1. Its gaps therefore accumulate at s.

## References

- Truth anchor: `D5/S3/Topology/Measures/MarchwickiOddCentre.claim`
- Truth anchor: `D5/S3/Topology/Measures/MarchwickiOddCentre.result`
