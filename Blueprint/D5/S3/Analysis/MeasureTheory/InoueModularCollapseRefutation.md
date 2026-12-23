# Inoué’s Modular Collapse Conjecture

## Abstract

A regular Borel measure on the discrete integers scales by one half under translation by one.

**Definition 1.1 (The left modular collapse claim).**

Lean statement: `D5/S3/Analysis/MeasureTheory/InoueModularCollapseRefutation.claim`

*Formalization.* `D5/S3/Analysis/MeasureTheory/InoueModularCollapseRefutation.claim` (`✓ std3`).

*Citation.* Takao Inoué (2026). *Haar-Type Measures on Topological Quasigroups and Kunen’s Theorem*. DOI: [10.48550/arXiv.2603.06174](https://doi.org/10.48550/arXiv.2603.06174). URL: <https://arxiv.org/abs/2603.06174v2>.

*Commentary.*

For every locally compact Hausdorff topological quasigroup satisfying ((xy)z)y = x(y(zy)), take any regular Borel measure and any positive real function j that scales it under left-translation pushforward. Conjecture 1 asserts j(a) = 1 for every a. The closed Lean proposition quantifies over carriers in Type, which includes the integer counterexample.

**Theorem 1.2 (Weighted counting measure on the integers).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/MeasureTheory/InoueModularCollapseRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/inoue-2026-modular-collapse-conjecture` (refuted) by `D5/S3/Analysis/MeasureTheory/InoueModularCollapseRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"inoue-2026-modular-collapse-conjecture","declaration_gid":"D5/S3/Analysis/MeasureTheory/InoueModularCollapseRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Takao Inoué (2026). *Haar-Type Measures on Topological Quasigroups and Kunen’s Theorem*. DOI: [10.48550/arXiv.2603.06174](https://doi.org/10.48550/arXiv.2603.06174). URL: <https://arxiv.org/abs/2603.06174v2>.

*Commentary.*

Inoué’s §9 computes the right translation of left Haar measure on the affine group. Pushing that measure forward by inversion gives a counterexample with left scalar 1/2 at (2, 0) and right scalar one everywhere.

Addition on the discrete integers is associative, and subtraction gives both continuous divisions. Give each integer n mass 2ⁿ. Finite singleton masses give local finiteness, and the measure is regular on this countable discrete space. Its mass at zero is one.

The preimage of {b} under right translation by a is {b − a}. Since 2^(b−a) = 2^(−a) · 2^b, countable measure extensionality gives the right pushforward law. Commutativity gives the left law with the same scalar. At a = 1 the left scalar is 1/2, contradicting the claimed value of one.

## References

- Truth anchor: `D5/S3/Analysis/MeasureTheory/InoueModularCollapseRefutation.claim`
- Truth anchor: `D5/S3/Analysis/MeasureTheory/InoueModularCollapseRefutation.result`
