# Kriepke’s bifix-free cycle conjecture

## Abstract

Bifix-free cyclic binary updates have word-independent fixed-point and cycle counts.

**Definition 1.1 (Bifix-free words).**

$$\forall m:\mathbb{N}, \forall w:\operatorname{Fin}\left(m\right)\to \operatorname{ZMod}\left(2\right), \operatorname{BifixFree}\left(w\right)\iff \left(\forall l:\mathbb{N}, 0< l< m\implies \exists a:\operatorname{Fin}\left(l\right), \operatorname{w}\left(a\right)\neq \operatorname{w}\left(m-l+a\right)\right)$$

*Formalization.* `D5/S1/Dynamics/PeriodicOrbits/BifixCycles/Kriepke.BifixFree` (`✓ std3`).

*Citation.* Björn Kriepke (2026). *Shift-invariant functions with the polynomial composition property*. DOI: [10.48550/arXiv.2611.41513](https://doi.org/10.48550/arXiv.2611.41513). URL: <https://arxiv.org/pdf/2611.41513v1#page=87>.

*Commentary.*

The two compared letters lie in the prefix and suffix of the same nonzero proper length. Indices of a word are numbered from zero.

**Definition 1.2 (The reference word).**

$$\forall m:\mathbb{N}, \forall r:\operatorname{Fin}\left(m\right), \operatorname{reference}\left(m, r\right)=\operatorname{indicator}\left(r+1=m\right)$$

*Formalization.* `D5/S1/Dynamics/PeriodicOrbits/BifixCycles/Kriepke.reference` (`✓ std3`).

*Citation.* Björn Kriepke (2026). *Shift-invariant functions with the polynomial composition property*. DOI: [10.48550/arXiv.2611.41513](https://doi.org/10.48550/arXiv.2611.41513). URL: <https://arxiv.org/pdf/2611.41513v1#page=87>.

*Commentary.*

The indicator is valued in ZMod 2. This is the word of m−1 zeros followed by one.

**Definition 1.3 (Actual cyclic update).**

$$\forall n:\mathbb{N}, \forall m:\mathbb{N}, \forall w:\operatorname{Fin}\left(m\right)\to \operatorname{ZMod}\left(2\right), \forall x:\operatorname{ZMod}\left(n\right)\to \operatorname{ZMod}\left(2\right), \forall s:\operatorname{ZMod}\left(n\right), \operatorname{update}\left(n, w, x, s\right)=\operatorname{x}\left(s\right)+\operatorname{indicator}\left(\forall r:\operatorname{Fin}\left(m\right), \operatorname{x}\left(s+1+r\right)=\operatorname{w}\left(r\right)\right)$$

*Formalization.* `D5/S1/Dynamics/PeriodicOrbits/BifixCycles/Kriepke.update` (`✓ std3`).

*Citation.* Björn Kriepke (2026). *Shift-invariant functions with the polynomial composition property*. DOI: [10.48550/arXiv.2611.41513](https://doi.org/10.48550/arXiv.2611.41513). URL: <https://arxiv.org/pdf/2611.41513v1#page=87>.

*Commentary.*

The indicator adds one precisely when the word occurs at s+1, …, s+m in the input. The offset is read in ZMod n and the addition of the indicator is in ZMod 2.

**Theorem 1.4 (Fixed points of every iterate).**

$$\forall n:\mathbb{N}, 0< n\implies \forall m:\mathbb{N}, \forall w v:\operatorname{Fin}\left(m\right)\to \operatorname{ZMod}\left(2\right), 2\leq m\implies \operatorname{BifixFree}\left(w\right)\implies \operatorname{BifixFree}\left(v\right)\implies \forall t:\mathbb{N}, \operatorname{fixedCount}\left(\operatorname{update}\left(n, w\right), t\right)=\operatorname{fixedCount}\left(\operatorname{update}\left(n, v\right), t\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/PeriodicOrbits/BifixCycles/Kriepke.fixed_count_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Björn Kriepke (2026). *Shift-invariant functions with the polynomial composition property*. DOI: [10.48550/arXiv.2611.41513](https://doi.org/10.48550/arXiv.2611.41513). URL: <https://arxiv.org/pdf/2611.41513v1#page=87>.

*Acknowledgement.* C. Lyu, D. Zheng, M. Yuan, L. Hu (2026). *Shift-Invariant Permutations with Polynomial Composition: Construction and Algebraic Structure*. DOI: [10.48550/arXiv.2609.31174](https://doi.org/10.48550/arXiv.2609.31174). URL: <https://arxiv.org/abs/2609.31174v2>.

*Acknowledgement.* X. X. Zhao, D. Tang, Z. X. Wang (2026). *A family of invertible shift-invariant maps with strong arithmetic properties*. URL: <https://eprint.iacr.org/2026/1249>.

*Commentary.*

Dimension positivity is represented in Lean by the NeZero n instance. For equal-length bifix-free words w and v, the number of states fixed by the t-th iterate is equal for every natural t, including zero, when m ≥ 2. Complementing every bit intertwines a word’s update with its complemented word’s update and preserves bifix-freeness, so the final bit can be taken to be one.

A mask with j+1 blocks has j prefix blocks with an unconstrained final position and then a full word. Two overlapping placements whose starts differ by a nonmultiple of m would force a proper border, using the terminal full block of one of the two masks. For cyclic offsets reaching the same coordinate, subtract the smaller offset from the larger. The difference is a lift of the start gap within the earlier mask, so the overlap lemma forces equal residues. This argument includes two offsets in the same mask and arbitrarily many wraps.

For any finite family of placements, unequal residues at one constrained coordinate give an empty intersection. Otherwise restriction to the coordinates outside the union U gives exactly 2 to the power n−|U| assignments. Both cases depend only on the placements and lengths. Finite inclusion–exclusion gives the cardinality of each exact profile of mask occurrences.

After one update the (j+1)-block indicator is the sum of its former value and the former (j+2)-block indicator. A present input mask forbids changes at prefix positions. For a present output mask the last changed prefix position would give a proper border, with a separate check on the terminal bit. Pascal’s rule gives binomial coefficients reduced in ZMod 2. A state is fixed precisely when the weighted mask indicators sum to zero at every site. The exact-profile counts therefore give every fixed-point count.

**Theorem 1.5 (Equality of actual cycle counts).**

$$\forall n:\mathbb{N}, 0< n\implies \forall m:\mathbb{N}, \forall w:\operatorname{Fin}\left(m\right)\to \operatorname{ZMod}\left(2\right), 2\leq m\implies \operatorname{BifixFree}\left(w\right)\implies \forall d:\mathbb{N}, 0< d\implies \operatorname{card}\left(\operatorname{Orbits}\left(\operatorname{update}\left(n, w\right), d\right)\right)=\operatorname{card}\left(\operatorname{Orbits}\left(\operatorname{update}\left(n, \operatorname{reference}\left(m\right)\right), d\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/PeriodicOrbits/BifixCycles/Kriepke.result` (`✓ std3`). ∎

*Resolves.* `Problems/kriepke-2026-bifix-free-cycle-counts` (proved) by `D5/S1/Dynamics/PeriodicOrbits/BifixCycles/Kriepke.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"kriepke-2026-bifix-free-cycle-counts","declaration_gid":"D5/S1/Dynamics/PeriodicOrbits/BifixCycles/Kriepke.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Björn Kriepke (2026). *Shift-invariant functions with the polynomial composition property*. DOI: [10.48550/arXiv.2611.41513](https://doi.org/10.48550/arXiv.2611.41513). URL: <https://arxiv.org/pdf/2611.41513v1#page=87>.

*Acknowledgement.* C. Lyu, D. Zheng, M. Yuan, L. Hu (2026). *Shift-Invariant Permutations with Polynomial Composition: Construction and Algebraic Structure*. DOI: [10.48550/arXiv.2609.31174](https://doi.org/10.48550/arXiv.2609.31174). URL: <https://arxiv.org/abs/2609.31174v2>.

*Acknowledgement.* X. X. Zhao, D. Tang, Z. X. Wang (2026). *A family of invertible shift-invariant maps with strong arithmetic properties*. URL: <https://eprint.iacr.org/2026/1249>.

*Commentary.*

OrbitCounting.delta_fixed_count recovers each period-weighted multiplicity from fixed-point counts. Cancelling the positive period and applying OrbitCounting.multiplicity_eq_orbit_card gives the literal cardinality of the actual oriented cycles modulo the choice of starting point. The dimension can be divisible by m, where the updates are noninvertible. Zhao–Tang–Wang’s Section IV-B counts base-mask fixed points in the range 2 ≤ m < n with m ∤ n.

## References

- Truth anchor: `D5/S1/Dynamics/PeriodicOrbits/BifixCycles/Kriepke.BifixFree`
- Truth anchor: `D5/S1/Dynamics/PeriodicOrbits/BifixCycles/Kriepke.fixed_count_eq`
- Truth anchor: `D5/S1/Dynamics/PeriodicOrbits/BifixCycles/Kriepke.reference`
- Truth anchor: `D5/S1/Dynamics/PeriodicOrbits/BifixCycles/Kriepke.result`
- Truth anchor: `D5/S1/Dynamics/PeriodicOrbits/BifixCycles/Kriepke.update`
- Dependency: [D5/S1/Dynamics/PeriodicOrbits/OrbitCounting](../OrbitCounting.md)
