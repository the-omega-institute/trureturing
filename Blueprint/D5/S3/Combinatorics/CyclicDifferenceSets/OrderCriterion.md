# Exact orders for the four doubling marks

## Abstract

Exact orders for the four doubling marks.

**Theorem 1.1 (Exact orders for the four doubling marks).**

$$\forall q \in \mathbb{N}, 2 \le q \Rightarrow \forall D \in \operatorname{Finset}\left(\operatorname{R}\left(q\right)\right), \operatorname{Perfect}\left(D\right) \Rightarrow ((\exists u \in \operatorname{Units}\left(\operatorname{R}\left(q\right)\right), \exists t \in \operatorname{R}\left(q\right), \lvert \operatorname{Marks}\left(q\right) \rvert = 4 \land \operatorname{Marks}\left(q\right) \subseteq \operatorname{Image}\left(D, x \mapsto u \cdot x + t\right)) \Leftrightarrow (\operatorname{Even}\left(q\right) \land 8 \le q))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/CyclicDifferenceSets/OrderCriterion.affineContains_iff_even_and_eight_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Boris Alexeev; Dustin G. Mixon (2025). *Forbidden Sidon subsets of perfect difference sets, featuring a human-assisted proof*. DOI: [10.48550/arXiv.2510.19804](https://doi.org/10.48550/arXiv.2510.19804). URL: <https://arxiv.org/abs/2510.19804v2>.

*Commentary.*

Here R(q) is the residue ring modulo q² + q + 1, Units(R(q)) is its group of units, and Marks(q) is the image of {1, 2, 4, 8} in R(q). Perfect(D) means that each nonzero residue occurs exactly once as an ordered difference of members of D. The assertion concerns each existing perfect difference set in that ring, with q an arbitrary natural number at least two.

Necessity follows from the doubling counts, including the exclusion at q = 6 modulo 43. For sufficiency at even order q ≥ 8, take the unique translate B closed under doubling. In the one-prime case, if all members were nonunits, they would all be divisible by the same prime and could not represent difference 1. The projection estimates give a unit for supports of sizes two through nine except q = 16, and the product estimate and inclusion–exclusion give a unit at every larger support.

At q = 16 the modulus is 273 = 3·7·13. A nonunit x outside the multiples of 13 is divisible by 3 or 7. For 3 dividing x, the proof equates x − 2⁹x with 2³x − 2⁶x because their coefficient difference is −5·91. For 7 dividing x, it equates x − 2¹⁰x with 2x − 2⁷x because their coefficient difference is −23·39. In each case reduction modulo 13 shows that the common difference is nonzero and the two ordered pairs have different first entries. Perfection forbids each collision. If every member were a nonunit, all members would be divisible by 13 and difference 1 would be missing.

With a unit d in B, the residues d, 2d, 4d, and 8d belong to B and multiplication by d⁻¹ gives the desired affine image. The marks are distinct because the modulus is greater than 8.

The first multiplier theorem gives the existence of a doubling translate at even order, as recorded by Gordon in Theorem 2. The uncentered projection moment is the identity in Baumert–Gordon Theorem 3.1, equation (5).

Alexeev–Mixon §3 proves the prime-order obstruction and gives an order-eight example. Their Hall–Baer argument in §5 supplies the odd-order obstruction. Will Sawin’s comment under David E. Speyer’s MathOverflow answer 503157 gives eventual existence for classical Singer sets over powers of two. The centered projection estimate and the bounds across all prime support sizes supply the forward implication here. Alexeev–Mixon §8 asks for the minimum size s of a universally forbidden integer Sidon set and for the sets attaining that size. The triple-extension result and the five-point example give 4 ≤ s ≤ 5. The minimum and its classification remain open.

## References

- Truth anchor: `D5/S3/Combinatorics/CyclicDifferenceSets/OrderCriterion.affineContains_iff_even_and_eight_le`
- Dependency: [D5/S3/Combinatorics/CyclicDifferenceSets/DoublingChain](DoublingChain.md)
- Dependency: [D5/S3/Combinatorics/CyclicDifferenceSets/UnitArithmetic](UnitArithmetic.md)
- Dependency: [D5/S3/Combinatorics/CyclicDifferenceSets/UnitExistence](UnitExistence.md)
