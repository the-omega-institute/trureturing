# Fractional coordinates at the sharp five-row threshold

## Abstract

Fractional coordinates at the sharp five-row threshold

**Theorem 1.1 (Failure to beat the sharp threshold forces the exceptional oriented pattern).**

Lean statement: `D5/S3/Combinatorics/Polycubes/FiveRowEqualityCorner.necessary_fraction_pattern`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/FiveRowEqualityCorner.necessary_fraction_pattern` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a score box with integer endpoints and integer row offsets, at most five rows, and an extreme score point. Every row coefficient equals one or minus one. Twice a positive integer at most three makes every coordinate of the point, including its score, an integer. Suppose every integer point in the box has a row with score at most the extreme score minus seven sixths.

Exactly four coordinates are fractional. Orient each from its nearest integer toward the fractional point. Up to a permutation, their distances are one sixth, one third, one third, and one third. After relabeling the five rows, their oriented coefficients are --++, -+-+, -++-, +---, and ++++ in that coordinate order, where plus denotes one and minus denotes minus one.

With at most three fractional coordinates, nearest rounding or a corner distinct from every row's opposite corner gives a strictly better threshold. With four fractional coordinates, all rows are tight. Their scaled signed fractional parts have a common residue. The finite cover test leaves only the exceptional residue, and an isolating corner forces each of its five rows to occur.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/FiveRowEqualityCorner.necessary_fraction_pattern`
- Dependency: [D5/S3/Combinatorics/Polycubes/FiveRowEvenRadius](FiveRowEvenRadius.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/FiveRowSharpRounding](FiveRowSharpRounding.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/FourRowVertex](FourRowVertex.md)
