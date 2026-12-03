# An Eight-Letter Counterexample to the Dihedral Shuffle-Square Conjecture

## Abstract

The even ternary word 00011022 refutes Conjecture 2 on dihedral shuffle squares.

**Definition 1.1 (Dihedral action on positions).**

$$\forall n \in Nat,\; \forall k \in \operatorname{ZMod}\left(n\right),\; \forall i \in \operatorname{Fin}\left(n\right),\; \begin{aligned}\operatorname{dihedralPosition}\left(\operatorname{DihedralGroup}.\operatorname{r}\left(k\right), i\right) = \left(k + \left(i.\operatorname{val} : \operatorname{ZMod}\left(n\right)\right)\right).\operatorname{val}\\\operatorname{dihedralPosition}\left(\operatorname{DihedralGroup}.\operatorname{sr}\left(k\right), i\right) = \left(-\left(k + \left(i.\operatorname{val} : \operatorname{ZMod}\left(n\right)\right)\right)\right).\operatorname{val}\end{aligned}$$

*Formalization.* `D5/S1/Words/DihedralTernaryCounterexample.dihedralPosition` (`✓ std3`).

*Citation.* Jarosław Grytczuk, Bartłomiej Pawlik, Mariusz Pleszczyński (2024). *Variations on shuffle squares*. DOI: [10.48550/arXiv.2308.13882](https://doi.org/10.48550/arXiv.2308.13882). URL: <https://arxiv.org/abs/2308.13882v2>.

*Commentary.*

On positions numbered from zero, the rotations add a residue and the reflections negate a translated residue modulo the half length. The constructor formulas give all rotations and reflections. For an empty half there are no positions.

**Definition 1.2 (Dihedral shuffle squares).**

$$\forall word \in \operatorname{List}\left(\operatorname{Fin}\left(3\right)\right),\; \operatorname{IsDihedralShuffleSquare}\left(word\right) \Leftrightarrow \left(\exists n \in Nat,\; \exists side \in \operatorname{Fin}\left(word.\operatorname{length}\right) \to Bool,\; \operatorname{let} left := \operatorname{List}.\operatorname{map}\left(word.\operatorname{get}, \operatorname{List}.\operatorname{filter}\left(side, \operatorname{List}.\operatorname{finRange}\left(word.\operatorname{length}\right)\right)\right), \operatorname{let} right := \operatorname{List}.\operatorname{map}\left(word.\operatorname{get}, \operatorname{List}.\operatorname{filter}\left(\left(fun i \mapsto !side\left(i\right)\right), \operatorname{List}.\operatorname{finRange}\left(word.\operatorname{length}\right)\right)\right), \begin{aligned}left.\operatorname{length} = n \land right.\operatorname{length} = n\\\land \left(\exists g \in \operatorname{DihedralGroup}\left(n\right),\; \left(\forall i \in \operatorname{Fin}\left(n\right),\; \operatorname{List}.\operatorname{getD}\left(left, i.\operatorname{val}, 0\right) = \operatorname{List}.\operatorname{getD}\left(right, \operatorname{dihedralPosition}\left(g, i\right), 0\right)\right) \lor \left(\forall i \in \operatorname{Fin}\left(n\right),\; \operatorname{List}.\operatorname{getD}\left(right, i.\operatorname{val}, 0\right) = \operatorname{List}.\operatorname{getD}\left(left, \operatorname{dihedralPosition}\left(g, i\right), 0\right)\right)\right)\end{aligned}\right)$$

*Formalization.* `D5/S1/Words/DihedralTernaryCounterexample.IsDihedralShuffleSquare` (`✓ std3`).

*Citation.* Jarosław Grytczuk, Bartłomiej Pawlik, Mariusz Pleszczyński (2024). *Variations on shuffle squares*. DOI: [10.48550/arXiv.2308.13882](https://doi.org/10.48550/arXiv.2308.13882). URL: <https://arxiv.org/abs/2308.13882v2>.

*Commentary.*

A Boolean function assigns every position to one subsequence. Starting from the increasing list of positions, filtering by the function and its complement produces the two scattered subwords in input order. The length equalities ensure that the indices used by List.getD are in bounds, since a dihedral residue at a position in Fin n is below n. Either direction of comparison witnesses the source's similarity relation.

**Definition 1.3 (Conjecture 2).**

$$claim \Leftrightarrow \left(\forall word \in \operatorname{List}\left(\operatorname{Fin}\left(3\right)\right),\; \left(\forall a \in \operatorname{Fin}\left(3\right),\; \operatorname{Even}\left(\operatorname{List}.\operatorname{count}\left(a, word\right)\right)\right) \Rightarrow \operatorname{IsDihedralShuffleSquare}\left(word\right)\right)$$

*Formalization.* `D5/S1/Words/DihedralTernaryCounterexample.claim` (`✓ std3`).

*Citation.* Jarosław Grytczuk, Bartłomiej Pawlik, Mariusz Pleszczyński (2024). *Variations on shuffle squares*. DOI: [10.48550/arXiv.2308.13882](https://doi.org/10.48550/arXiv.2308.13882). URL: <https://arxiv.org/abs/2308.13882v2>.

*Commentary.*

Grytczuk, Pawlik and Pleszczyński state Conjecture 2 in Section 2.3 of arXiv:2308.13882v2: “Every even ternary word is a shuffle γ-square for a dihedral permutation γ.” The domain includes every finite word over Fin 3. Each letter count is required to be even.

**Theorem 1.4 (The even word 00011022).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/DihedralTernaryCounterexample.result` (`✓ std3`). ∎

*Resolves.* `Problems/grytczuk-pawlik-pleszczynski-dihedral-shuffle-squares` (refuted) by `D5/S1/Words/DihedralTernaryCounterexample.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"grytczuk-pawlik-pleszczynski-dihedral-shuffle-squares","declaration_gid":"D5/S1/Words/DihedralTernaryCounterexample.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Commentary.*

The word has four zeros, two ones and two twos. A split with matching letter counts must give each half two zeros, one one and one two. The half receiving two of the first three zeros reads 0012, while the half receiving the later zero reads 0102. Their zeros are cyclically adjacent and cyclically opposite, respectively. A square symmetry preserves that distinction. The Lean proof exhausts the Boolean position assignments and checks both comparisons under every element of the dihedral group.

## References

- Truth anchor: `D5/S1/Words/DihedralTernaryCounterexample.IsDihedralShuffleSquare`
- Truth anchor: `D5/S1/Words/DihedralTernaryCounterexample.claim`
- Truth anchor: `D5/S1/Words/DihedralTernaryCounterexample.dihedralPosition`
- Truth anchor: `D5/S1/Words/DihedralTernaryCounterexample.result`
