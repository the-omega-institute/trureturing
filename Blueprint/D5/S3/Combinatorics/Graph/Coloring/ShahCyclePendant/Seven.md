# Shah’s question for the octagon with seven leaves

## Abstract

The ordinary Ramsey number of an octagon with seven leaves at a single vertex is twenty-one.

**Theorem 1.1 (The exact Ramsey number).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Seven.ramsey_twenty_one`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Seven.ramsey_twenty_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Om Shah (2026). *The Ramsey number of a hexagon with k pendant edges at one vertex is 2k+5 for even k≥4*. DOI: [10.48550/arXiv.2612.03131](https://doi.org/10.48550/arXiv.2612.03131). URL: <https://arxiv.org/html/2612.03131v1#S6.Thmtheorem1>.

*Acknowledgement.* Richard M. Low and Ardak Kapbasov (2026). *Diagonal graph Ramsey numbers of even cycles with pendant edges*. URL: <https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p221.pdf#page=8>.

*Commentary.*

Every red-blue coloring of the complete graph on 21 vertices contains a monochromatic copy of the octagon with seven pendant edges at vertex zero. The copy preserves all target edges under an injective map. This resolves the pair n = 8 and k = 7 of Shah’s Question 6.1.

The lower coloring uses two red cliques of order ten with every crossing edge blue. Restriction to smaller orders supplies the lower bound. This is the coloring used in Theorem 3.6 of Low and Kapbasov.

At order 21 the proof treats degree ten in both colors and maximum degree eleven by neighborhood counting. Degree at least twelve in one color reduces to eight marked crossing cases. Their mark counts are (4, 8), (4, 9), (4, 10), (5, 8), (5, 9), (6, 8), (7, 7), and (8, 6). Lean checks the witness of each initial clause and checks each LRAT deduction against the same formula.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Seven.ramsey_twenty_one`
