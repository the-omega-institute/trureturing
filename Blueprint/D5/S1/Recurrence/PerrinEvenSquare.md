# Square exclusion at even Perrin indices

## Abstract

No even-index Perrin term is the square of an integer base at least two.

**Theorem 1.1 (Even-index exclusion for all integer bases at least two).**

$$\forall m \in \mathbb{N}, z \in \mathbb{Z},\; 2 \le z \Rightarrow R_{2 \cdot m} \ne z^{2}$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/PerrinEvenSquare.perrin_even_ne_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Youba Bagayoko; Cherif B. Deme; Bernadette Faye (2026). *Perfect powers with bases up to 10^4 in the Perrin and Padovan sequences*. URL: <https://arxiv.org/abs/2612.06222v1>.

*Acknowledgement.* Kunle Adegoke (2019). *Summation Identities Involving Padovan and Perrin Numbers*. URL: <https://arxiv.org/abs/1812.03241v2>.

*Commentary.*

The even Perrin terms for m from 0 through 5 are 3, 2, 2, 5, 10 and 17. The comparison at larger m uses the roots α, β and the conjugate of β of X³ − X − 1. The real root α lies between 5/4 and 4/3, and the other two roots have squared modulus 1/α. Matching the three seeds and solving the recurrence in both directions gives the sum of the three signed root powers for every integer index.

For m ≥ 6 put T = αᵐ and u = |β|ᵐ. Then T > 5 because α⁶ = (α + 1)², and u² = 1/T. The root sum bounds |Rₘ − T| by 2u < 9/10. A square R₂ₘ = z² would give |z² − T²| ≤ 2/T. Dividing by z + T ≥ T gives |z − T| ≤ 2/T² < 1/10. Thus |z − Rₘ| < 1 and the two integers coincide.

The root product is one, so each product of two roots is the reciprocal of the third. Expanding Rₘ² gives Rₘ² − R₂ₘ = 2R₋ₘ, the signed doubling identity of Adegoke, Theorem 1, equation (1.33). A square would force R₋ₘ = 0. The signed zero classification gives −m = 1, which is impossible for m ≥ 0.

This proves the Perrin square case at even indices of Bagayoko, Deme and Faye's Conjecture 4.5. It also excludes every positive even exponent at those indices by taking the proposed square base to be the original base raised to half the exponent. Odd indices, odd prime exponents and the Padovan clause are outside the conclusion.

## References

- Truth anchor: `D5/S1/Recurrence/PerrinEvenSquare.perrin_even_ne_square`
- Dependency: [D5/S1/Recurrence/PerrinTrace](PerrinTrace.md)
