# From rational profiles to walk probabilities

## Abstract

Every feasible rational profile weighting is attained by a balanced graph.

**Theorem 1.1 (Exact rational realization).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/ColorSurvival/ReverseReadout.exists_probability_of_feasible`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/ColorSurvival/ReverseReadout.exists_probability_of_feasible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At every natural horizon and positive degree, a feasible rational profile weighting has the survival readout of a nonempty finite simple d-regular graph with a balanced two-coloring. A common denominator gives integer multiplicities. The degree and reciprocity constraints give the prescribed neighbor counts. Induction on the walk length recovers the recorded counts, and the realized profile frequencies are exactly the initial weights.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/ColorSurvival/ReverseReadout.exists_probability_of_feasible`
- Dependency: [D5/S3/Combinatorics/Graph/Walks/ColorSurvival/Forward](Forward.md)
- Dependency: [D5/S3/Combinatorics/Graph/Walks/ColorSurvival/Realization](Realization.md)
