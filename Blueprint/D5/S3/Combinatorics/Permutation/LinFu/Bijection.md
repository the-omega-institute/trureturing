# The Lin–Fu four-statistic bijection

## Abstract

One all-order bijection jointly preserves the four statistics of Lin and Fu Conjecture 4.2.

**Definition 1.1 (The permutation-to-sequence equivalence).**

Lean statement: `D5/S3/Combinatorics/Permutation/LinFu/Bijection.linFuEquiv`

*Formalization.* `D5/S3/Combinatorics/Permutation/LinFu/Bijection.linFuEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Zhicong Lin, Shishuo Fu (2021). *On 120-avoiding inversion and ascent sequences*. DOI: [10.1016/j.ejc.2020.103282](https://doi.org/10.1016/j.ejc.2020.103282). URL: <https://arxiv.org/html/2003.11813v1#S4.Thmtheorem2>.

*Commentary.*

Fix a natural number n. The source consists of permutations p of 1 through n. The forbidden occurrence uses zero-based positions i, i+1, j, k with i+1 < j < k < n and values p[j] < p[i] < p[i+1] < p[k]. The target consists of length-n lists e with 0 ≤ e[i] ≤ i and no positions i < j < k with e[i] = e[j] > e[k]. Both families contain the empty list at n = 0.

Cut the permutation at its minimum, standardize the two factors, and keep the ordered split of their labels. Recursion on the two factors gives an increasing ordered tree with increasing leaves. The threshold correction on the right factor compensates for reattaching it and preserves the weighted statistic needed for right maxima. The inverse reads the canonical tree cut, undoes the correction and restores both label sets.

The sequence equivalence encodes successive deletions of the initial zero by the ordered sequence of tree expansions. Its inverse uses the expansion slots to restore the changed zeros. Compose the permutation-to-tree equivalence with the inverse of this sequence-to-tree equivalence. The inverse of the composite runs these two equivalences in the opposite directions.

**Theorem 1.2 (Lin and Fu Conjecture 4.2).**

Lean statement: `D5/S3/Combinatorics/Permutation/LinFu/Bijection.linFu_conjecture_4_2`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/LinFu/Bijection.linFu_conjecture_4_2` (`✓ std3`). ∎

*Resolves.* `Problems/lin-fu-2021-four-statistic-bijection` (proved) by `D5/S3/Combinatorics/Permutation/LinFu/Bijection.linFu_conjecture_4_2`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"lin-fu-2021-four-statistic-bijection","declaration_gid":"D5/S3/Combinatorics/Permutation/LinFu/Bijection.linFu_conjecture_4_2","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Zhicong Lin, Shishuo Fu (2021). *On 120-avoiding inversion and ascent sequences*. DOI: [10.1016/j.ejc.2020.103282](https://doi.org/10.1016/j.ejc.2020.103282). URL: <https://arxiv.org/html/2003.11813v1#S4.Thmtheorem2>.

*Commentary.*

For every n ≥ 0 there is an equivalence f between the two avoidance classes such that for every permutation p, the ordered quadruple (rmin(p), lmin(p), rmax(p), asc(p)) equals (zero(f(p)), max(f(p)), rmin(f(p)), rep(f(p))). The same f serves for all four coordinates and all members of the source at that order.

The permutation records are strict right minima, strict left minima and strict right maxima. Ascents use adjacent positions. On the sequence side, zero counts zeros, max counts zero-based positions with e[i] = i, rmin counts positions strictly smaller than every entry to their right, and rep counts positions whose value appeared earlier.

The common tree readouts are root degree, depth of the largest label, the threshold-zero weighted count C, and one less than the number of leaves. The fourth readout is zero for the singleton root. The zero-threshold argument also gives zero right minima for the empty sequence. Transport along the equivalence gives equality of the joint distributions.

Lin and Fu pose the joint equidistribution in §4, p. 11 of arXiv:2003.11813v1. Beaton and Britt restate it as Conjecture 1.4. Their Theorem 1.6 gives the projection to right minima, left minima and ascents on the permutation side. The weighted tree count supplies the right-maxima and sequence-right-minima comparison in the equivalence above.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/LinFu/Bijection.linFuEquiv`
- Truth anchor: `D5/S3/Combinatorics/Permutation/LinFu/Bijection.linFu_conjecture_4_2`
- Dependency: [D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/DistinctValues](InversionSequences/DistinctValues.md)
- Dependency: [D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/MaximumSites](InversionSequences/MaximumSites.md)
- Dependency: [D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/RightMinima](InversionSequences/RightMinima.md)
- Dependency: [D5/S3/Combinatorics/Permutation/LinFu/Recursion/PermutationTreeEquivalence](Recursion/PermutationTreeEquivalence.md)
