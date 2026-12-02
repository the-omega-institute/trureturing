# Evaluating the Grouped Count

## Abstract

The explicit binomial sum equals the conjectured cubic at every size at least three.

**Theorem 1.1 (The cubic for all sizes at least three).**

Lean statement: `D5/S1/Words/DoubleOccurrence/Arithmetic.explicitCount_formula`

*Proof.* Machine-checked in Lean as `D5/S1/Words/DoubleOccurrence/Arithmetic.explicitCount_formula` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Evaluate the cases n equals 3 and 4 directly. For n equals k plus 5, Pascal's rule reduces the weighted rows to 140 plus 144k plus 72 times the binomial coefficient k choose 2 plus 14 times k choose 3. The binomial polynomial identities give the cubic.

## References

- Truth anchor: `D5/S1/Words/DoubleOccurrence/Arithmetic.explicitCount_formula`
- Dependency: [D5/S1/Words/DoubleOccurrence/Weights](Weights.md)
