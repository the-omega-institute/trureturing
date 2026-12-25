# Denominators of Five-Row Signed Box Vertices

## Abstract

A common denominator of at most three for every vertex of a signed score box with at most five rows.

**Theorem 1.1 (A common vertex denominator of at most three).**

$$\operatorname{SignedBoxVertex}\left(x\right) \Rightarrow \exists d, \exists z, \operatorname{PositiveAtMostThree}\left(d\right) \land \operatorname{IntegerScale}\left(d, x, z\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/FiveRowVertex.common_denominator_vertex` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take integer lower and upper endpoints on a finite set of coordinates. There are at most five affine rows, with coefficients in {-1, 1} and integer offsets of common parity. The score coordinate is bounded above by every row. SignedBoxVertex(x) means an extreme point of this score polyhedron, with both its box and score coordinates.

The single natural multiplier d clears the score and every box coordinate. IntegerScale(d,x,z) says z is an integer vector on the same index set and d x = z.

Fix the endpoint coordinates. Subtract a tight reference row from the other tight rows to eliminate the score. Division by two and column orientation give a zero-one system on at most four strictly interior coordinates. The common offset parity and integer endpoints make the right-hand side integral. The active differences are injective.

Full column rank gives a nonsingular square row minor. Identity padding reduces its determinant bound to order four. Border the corresponding sign matrix by a row and column of ones. The bordered determinant is sixteen times the binary determinant. The Gram determinant equals the square of the bordered determinant. Hadamard's inequality bounds it by five to the fifth power, smaller than the square of sixty-four. The binary determinant magnitude is therefore at most three.

The adjugate identity clears the interior coordinates by that determinant magnitude. The endpoint coordinates are integral. Substituting in the reference equality clears the score by the same multiplier.

In a rectangle with a nonempty cover by at most five feasible positive sets, the mixed groups give integer endpoints and the unanimous groups give a common row offset. Hence the bound applies to that mixed-group score box for every integral radius. A common denominator describes the real vertices. The original grid loss also depends on which parity-grid points achieve the best score.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/FiveRowVertex.common_denominator_vertex`
- Dependency: [D5/S3/Arith/AbsoluteValues/Heights/Hadamard](../../Arith/AbsoluteValues/Heights/Hadamard.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/EffectiveFillPeriod](EffectiveFillPeriod.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/FourRowVertex](FourRowVertex.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ParityScoreRounding](ParityScoreRounding.md)
