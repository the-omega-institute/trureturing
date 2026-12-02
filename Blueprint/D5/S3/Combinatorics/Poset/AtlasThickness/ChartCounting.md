# Counting tight lower words in plane charts

## Abstract

Each plane map is tight on at most two to the word length lower words.

**Definition 1.1 (Tightness on one word).**

Lean statement: `D5/S3/Combinatorics/Poset/AtlasThickness/ChartCounting.Tight`

*Formalization.* `D5/S3/Combinatorics/Poset/AtlasThickness/ChartCounting.Tight` (`✓ std3`).

*Citation.* Stefan Felsner, Jędrzej Hodor, Giacomo Ortali, Alexander Wolff (2026). *Navigating Posets with Few Maps*. DOI: [10.48550/arXiv.2605.20877](https://doi.org/10.48550/arXiv.2605.20877). URL: <https://arxiv.org/html/2605.20877v3#S6.I1.i2>.

*Commentary.*

For a real coordinate pair assigned to each word, a word x is tight if for every word y, the order comparison from x to y holds exactly when both coordinates at x are at most those at y. This is the upper-set test in §1 of Felsner, Hodor, Ortali and Wolff, arXiv:2605.20877v3. The comparison includes equality and allows coordinate ties.

**Definition 1.2 (A family of charts covers every word).**

Lean statement: `D5/S3/Combinatorics/Poset/AtlasThickness/ChartCounting.IsAtlas`

*Formalization.* `D5/S3/Combinatorics/Poset/AtlasThickness/ChartCounting.IsAtlas` (`✓ std3`).

*Citation.* Stefan Felsner, Jędrzej Hodor, Giacomo Ortali, Alexander Wolff (2026). *Navigating Posets with Few Maps*. DOI: [10.48550/arXiv.2605.20877](https://doi.org/10.48550/arXiv.2605.20877). URL: <https://arxiv.org/html/2605.20877v3#S6.I1.i2>.

*Commentary.*

A family indexed by Fin k is an atlas if each map into the real plane is injective and each word is tight in at least one map. This specializes the plane-atlas definition in §1 to the word poset.

**Theorem 1.3 (A chart covers at most two branches at each prefix).**

Lean statement: `D5/S3/Combinatorics/Poset/AtlasThickness/ChartCounting.atlas_card_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/AtlasThickness/ChartCounting.atlas_card_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stefan Felsner, Jędrzej Hodor, Giacomo Ortali, Alexander Wolff (2026). *Navigating Posets with Few Maps*. DOI: [10.48550/arXiv.2605.20877](https://doi.org/10.48550/arXiv.2605.20877). URL: <https://arxiv.org/html/2605.20877v3#S6.I1.i2>.

*Commentary.*

For any word length m and any atlas with k maps, the theorem gives $3^{m} \le k \cdot 2^{m}$.

If tight lower words occur in all three first-letter branches of a map, choose one from each and compare them with the three upper first letters on a fixed tail. Every crossed comparison is weak dominance. Each diagonal fails in some coordinate, and any two failures on the same coordinate would make a strict cycle with the crossed comparisons. This is the obstruction of Lemma 3.16 applied to the first-letter branches.

A tight word remains tight on restricting the map to its own branch. Induction gives at most 2 to the power m tight all-lower words in each map, starting with the single empty word at length zero. The k maps must cover all 3 to the power m all-lower words, so the union bound gives the stated inequality.

## References

- Truth anchor: `D5/S3/Combinatorics/Poset/AtlasThickness/ChartCounting.IsAtlas`
- Truth anchor: `D5/S3/Combinatorics/Poset/AtlasThickness/ChartCounting.Tight`
- Truth anchor: `D5/S3/Combinatorics/Poset/AtlasThickness/ChartCounting.atlas_card_bound`
- Dependency: [D5/S3/Combinatorics/Poset/AtlasThickness/WordOrder](WordOrder.md)
