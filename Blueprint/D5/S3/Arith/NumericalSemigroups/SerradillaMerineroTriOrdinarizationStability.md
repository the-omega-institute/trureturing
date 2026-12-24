# Stabilization of tri-ordinarization depth counts

## Abstract

Stabilization of tri-ordinarization depth counts from genus 6j + 18.

**Definition 1.1 (The count at genus g and depth r).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/SerradillaMerineroTriOrdinarizationStability.t3Count`

*Formalization.* `D5/S3/Arith/NumericalSemigroups/SerradillaMerineroTriOrdinarizationStability.t3Count` (`✓ std3`).

*Citation.* José Miguel Serradilla-Merinero (2026). *Beyond quasi-ordinarization: swapping the multiplicity for a large gap*. DOI: [10.48550/arXiv.2612.26281](https://doi.org/10.48550/arXiv.2612.26281). URL: <https://arxiv.org/abs/2612.26281v1>.

*Commentary.*

A numerical semigroup is an additive submonoid of the nonnegative integers with finitely many gaps. Genus g means exactly g gaps. The multiplicity m is the least positive member. Section 6 requires m ≤ g − 2 and counts the positive members at most g − 2 to obtain depth r. The swap that removes m and inserts the third-largest gap must be closed under addition. It retains zero and has finite complement. Each genus-g semigroup contains every integer at least 2g, so membership below 2g determines it.

**Theorem 1.2 (The counts stabilize for every fixed depth deficit).**

$$\forall j \in \mathbb{N}, g \in \mathbb{N},\; 6 \cdot j + 18 \le g \Rightarrow \operatorname{t3Count}\left(g, \left\lfloor\frac{g}{2}\right\rfloor - 2 - j\right) = \operatorname{t3Count}\left(6 \cdot j + 18, \left\lfloor\frac{6 \cdot j + 18}{2}\right\rfloor - 2 - j\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/SerradillaMerineroTriOrdinarizationStability.t3Count_stabilizes` (`✓ std3`). ∎

*Resolves.* `Problems/serradilla-merinero-2026-tri-ordinarization-stabilization` (proved) by `D5/S3/Arith/NumericalSemigroups/SerradillaMerineroTriOrdinarizationStability.t3Count_stabilizes`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"serradilla-merinero-2026-tri-ordinarization-stabilization","declaration_gid":"D5/S3/Arith/NumericalSemigroups/SerradillaMerineroTriOrdinarizationStability.t3Count_stabilizes","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* José Miguel Serradilla-Merinero (2026). *Beyond quasi-ordinarization: swapping the multiplicity for a large gap*. DOI: [10.48550/arXiv.2612.26281](https://doi.org/10.48550/arXiv.2612.26281). URL: <https://arxiv.org/abs/2612.26281v1>.

*Acknowledgement.* Maria Bras-Amorós (2012). *The ordinarization transform of a numerical semigroup and semigroups with a large number of intervals*. DOI: [10.48550/arXiv.1203.5000](https://doi.org/10.48550/arXiv.1203.5000). URL: <https://arxiv.org/abs/1203.5000v1>.

*Commentary.*

This answers the eventual stabilization clause of Question 8.1. The reference genus is 6j + 18, where the depth is 2j + 7. All compared depths are positive.

High ordinarization forces even membership up to genus g, as in the parity argument of Bras-Amorós. There is an even tail starting at 4(j + 1), and the three largest gaps are odd and above the start of that tail. Shift the odd members up by two and fix the even members. The inverse shifts the odd members down by two. The move adds one gap overall, preserves multiplicity, and raises the three largest gaps by two.

The even tail puts twice the third-largest gap in the swap. Differences between the largest gaps remain the same even integers, so the closure test for the swap is invariant. Depth increases by one when g is odd and stays fixed when g is even. Induction on the resulting bijections at adjacent genera compares every admissible genus with 6j + 18.

## References

- Truth anchor: `D5/S3/Arith/NumericalSemigroups/SerradillaMerineroTriOrdinarizationStability.t3Count`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/SerradillaMerineroTriOrdinarizationStability.t3Count_stabilizes`
- Dependency: [D5/S3/Arith/NumericalSemigroups/SerradillaMerineroTriOrdinarizationStabilityParity](SerradillaMerineroTriOrdinarizationStabilityParity.md)
