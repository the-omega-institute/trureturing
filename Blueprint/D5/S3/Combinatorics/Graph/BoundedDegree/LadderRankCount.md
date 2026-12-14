# Binomial rank counts of open ladders

## Abstract

A binomial formula gives each static rank count with the exact boundary parity.

**Definition 1.1 (Gap count and orientations).**

Lean statement: `D5/S3/Combinatorics/Graph/BoundedDegree/LadderRankCount.rankFormula`

*Formalization.* `D5/S3/Combinatorics/Graph/BoundedDegree/LadderRankCount.rankFormula` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Robinson Higuita-Diaz, Lykos López, Alejandro Roldán-Correa (2026). *Random Sequential Adsorption versus the Uniform Ensemble of Jammed Configurations: Stochastic Dominance on Graphs*. URL: <https://arxiv.org/html/2611.14718v3#S5.SS5.p2>.

*Commentary.*

Let e be the number of singleton ends and m the number of full columns. At positive rank k at most m+e, choose m+e−k empty slots from k−1+e possible slots. The orientation multiplier is two with no singleton end and one with exactly one. With two singleton ends the multiplier is one for equal rows at odd k or distinct rows at even k, and zero otherwise. Ranks above m+e have count zero. At rank zero only the empty graph has a configuration.

**Theorem 1.2 (Exact binomial rank count).**

Lean statement: `D5/S3/Combinatorics/Graph/BoundedDegree/LadderRankCount.jammedRankCount_columns`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BoundedDegree/LadderRankCount.jammedRankCount_columns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Robinson Higuita-Diaz, Lykos López, Alejandro Roldán-Correa (2026). *Random Sequential Adsorption versus the Uniform Ensemble of Jammed Configurations: Stochastic Dominance on Graphs*. URL: <https://arxiv.org/html/2611.14718v3#S5.SS5.p2>.

*Commentary.*

For every width, pair of optional end rows, and rank, the binomial formula equals the number of jammed configurations. After an occupied column, a further occupied full column uses the opposite row, either immediately or after one empty full column. This splits the suffix recurrence into the two summands of Pascal's identity. The terminal singleton fixes the final row whether it is occupied or dominated by its neighbor. With no full columns, one singleton gives one configuration at rank one. Two equally placed singletons give two configurations at rank one, and two in different rows give one configuration at rank two.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/BoundedDegree/LadderRankCount.jammedRankCount_columns`
- Truth anchor: `D5/S3/Combinatorics/Graph/BoundedDegree/LadderRankCount.rankFormula`
- Dependency: [D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed](LadderJammed.md)
